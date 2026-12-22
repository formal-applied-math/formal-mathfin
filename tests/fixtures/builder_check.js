// Checks of the builder's model (tests/test_site_builder.py runs this under node).
"use strict";
const assert = require("assert");
const path = require("path");
const B = require(path.join(__dirname, "../../tools/verify/site_assets/builder-core.js"));

let seed = 12345;
const rand = (n) => { seed = (seed * 1103515245 + 12345) % 2147483648; return Math.floor(seed / 65536) % n; };
const pick = (a) => a[rand(a.length)];
const number = () => pick(["0", "1", "-1", "2", "0.5", "-2.5", "1/3", "90", "100", "110", "-40", "7/4"]);
const leaf = () => rand(2) ? { o: "const", v: number() } : { o: "obs", t: "1" };
function payoff(depth) {
  if (depth === 0 || rand(4) === 0) return leaf();
  const op = pick(["add", "sub", "max", "max", "min", "mulL", "mulR", "call", "put"]);
  if (op === "mulL") return { o: "mul", a: { o: "const", v: number() }, b: payoff(depth - 1) };
  if (op === "mulR") return { o: "mul", a: payoff(depth - 1), b: { o: "const", v: number() } };
  if (op === "call" || op === "put") return { o: op, u: payoff(depth - 1), k: number() };
  return { o: op, a: payoff(depth - 1), b: payoff(depth - 1) };
}

// The compiled hedge and the payoff agree exactly at nonnegative rational prices.
let points = 0;
for (let i = 0; i < 400; i++) {
  const e = B.raw(payoff(4));
  assert.strictEqual(B.linearity(e, "1"), null);
  const h = B.compile(e, "1");
  const n = B.normalize(h);
  const prices = [B.Q(0n), B.Q(1000000n)];
  for (const [k] of h.calls) if (B.cmp(k, B.Q(0n)) >= 0) prices.push(k, B.add(k, B.Q(1n, 997n)));
  for (let j = 0; j < 12; j++) prices.push(B.Q(BigInt(rand(40000)), BigInt(1 + rand(199))));
  const f = B.pl(e);
  for (const s of prices) {
    const want = B.evalQ(e, () => s);
    for (const got of [B.hEval(h, s), B.hEval(n, s), B.plAt(f, s)])
      assert.strictEqual(B.cmp(got, want), 0, `${JSON.stringify(e)} at ${B.show(s)}: ${B.show(got)} != ${B.show(want)}`);
    points++;
  }
  // the exact piecewise-linear form also holds at negative prices
  for (const s of [B.Q(-1n), B.Q(-1234n, 7n)]) assert.strictEqual(B.cmp(B.plAt(f, s), B.evalQ(e, () => s)), 0);
  for (let j = 1; j < n.calls.length; j++) assert(B.cmp(n.calls[j - 1][0], n.calls[j][0]) < 0);
  assert(n.calls.every(([, w]) => w.n !== 0n));
}

// Numerals are exact.
assert.strictEqual(B.lit("0.1"), "0.1");
assert.strictEqual(B.lit("-2.50"), "(-2.5)");
assert.strictEqual(B.lit("1/3"), "(1 / 3)");
assert.strictEqual(B.lit("-7/4"), "(-1.75)");

// Untrusted trees are rebuilt from known blocks only.
const good = B.EXAMPLES[0].product;
assert.deepStrictEqual(B.validate({ ...good, extra: "x", __proto__: null }, "contract"), good);
const bad = [
  { o: "constructor" }, { o: "__proto__" }, { o: "const", v: "1" }, { o: "pay", t: "1) \n#eval 1", e: null },
  { o: "pay", t: "-1", e: null }, { o: "europeanCall", K: "1e9", T: "1" }, { o: "europeanCall", K: 100, T: "1" },
  { o: "europeanCall", K: "100", T: "1/0" }, { o: "fixedFlows", rows: [["1", "a"]] },
  { o: "arithAsianCall", K: "1", T: "1", ts: [] }, "pay",
];
for (const b of bad) assert.throws(() => B.validate(b, "contract"), undefined, JSON.stringify(b));
let deep = { o: "zeroCouponBond", T: "1" };
for (let i = 0; i < 40; i++) deep = { o: "scale", c: "1", a: deep };
assert.throws(() => B.validate(deep, "contract"));

// Every example and puzzle is complete, and every puzzle's solution closes its goal.
for (const x of B.EXAMPLES) {
  assert.strictEqual(B.holes(x.product), 0, x.id);
  assert.deepStrictEqual(B.validate(x.product, "contract"), x.product, x.id);
  const file = B.leanFile(x.product);
  assert(file.startsWith("import MathFinLib\n"), x.id);
}
for (const p of B.PUZZLES) {
  assert.strictEqual(B.check(p.goal, p.solution).open, 0, p.id);
  assert.strictEqual(B.check(p.goal, null).open, 1, p.id);
  assert(B.proofFile(p.goal, p.solution).includes("theorem goal"), p.id);
  // a puzzle is not closed by the lazy answers
  for (const s of ["refl", "algebra"]) assert(B.check(p.goal, { s, kids: [] }).open > 0, p.id + " " + s);
}
// The steps left in a puzzle's palette do not close it alone, and its own solution stays available.
for (const p of B.PUZZLES) {
  const away = B.shortcuts(p);
  for (const s of Object.keys(B.STEPS))
    if (!away.includes(s) && p.solution.s !== s) assert(B.check(p.goal, { s, kids: [] }).open > 0, p.id + " " + s);
  assert.deepStrictEqual(away, { parity: ["cases", "parity"], note: [] }[p.id] || ["cases"], p.id);
}
// A step does not snap onto a goal it does not match.
assert(!B.STEPS.box.apply({ l: B.fresh("boxSpread"), r: B.fresh("zeroCouponBond") }).ok);
assert(!B.STEPS.cases.apply({ l: B.fresh("europeanCall"), r: B.fresh("europeanPut") }).ok);
assert(!B.STEPS.cases.apply({ l: B.fresh("digitalCall"), r: B.fresh("digitalCall") }).ok);

// Refusals carry their reason.
const why = (product) => B.claims(product).no.map((n) => n.why).join(" ");
assert(why(B.fresh("digitalCall")).includes("jump"));
assert(why(B.EXAMPLES.find((x) => x.id === "power").product).includes("power"));
assert(why(B.EXAMPLES.find((x) => x.id === "asian").product).includes("date"));
console.log(`ok: 400 random payoffs, ${points} exact price points`);
