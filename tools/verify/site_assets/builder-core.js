// The builder's model, without the page: the block language (a mirror of
// MathFinLib/Contracts), exact rationals, the static-hedge compiler ported from
// Contracts/StaticHedge.lean, the Lean file writer, and the proof steps.
// Runs in the browser and under node (tests/test_site_builder.py).
(function (root) {
  "use strict";

  // ------------------------------------------------------------- rationals
  const gcd = (a, b) => { a = a < 0n ? -a : a; b = b < 0n ? -b : b; while (b) [a, b] = [b, a % b]; return a; };
  const Q = (n, d = 1n) => {
    if (d === 0n) throw new Error("division by zero");
    if (d < 0n) { n = -n; d = -d; }
    const g = gcd(n, d) || 1n;
    return { n: n / g, d: d / g };
  };
  const NUM = /^-?\d{1,9}(\.\d{1,6})?$|^-?\d{1,9}\/[1-9]\d{0,6}$/;
  const isNum = (s) => typeof s === "string" && NUM.test(s);
  const rat = (s) => {
    if (typeof s === "object") return s;
    if (!isNum(s)) throw new Error("not a number: " + s);
    if (s.includes("/")) { const [a, b] = s.split("/"); return Q(BigInt(a), BigInt(b)); }
    const [i, f = ""] = s.split(".");
    return Q(BigInt(i + f), 10n ** BigInt(f.length));
  };
  const add = (a, b) => Q(a.n * b.d + b.n * a.d, a.d * b.d);
  const neg = (a) => ({ n: -a.n, d: a.d });
  const sub = (a, b) => add(a, neg(b));
  const mul = (a, b) => Q(a.n * b.n, a.d * b.d);
  const div = (a, b) => Q(a.n * b.d, a.d * b.n);
  const cmp = (a, b) => { const x = a.n * b.d - b.n * a.d; return x < 0n ? -1 : x > 0n ? 1 : 0; };
  const ZERO = Q(0n), ONE = Q(1n);
  const num = (r) => Number(r.n) / Number(r.d);
  /** The exact decimal of a rational, or null if it has none. */
  const decimal = (r) => {
    let d = r.d, two = 0, five = 0;
    while (d % 2n === 0n) { d /= 2n; two++; }
    while (d % 5n === 0n) { d /= 5n; five++; }
    if (d !== 1n) return null;
    const k = Math.max(two, five);
    const m = (r.n < 0n ? -r.n : r.n) * (10n ** BigInt(k)) / r.d;
    let s = m.toString().padStart(k + 1, "0");
    if (k) s = s.slice(0, -k) + "." + s.slice(-k);
    return (r.n < 0n ? "-" : "") + s;
  };
  const show = (r) => decimal(r) ?? `${r.n}/${r.d}`;
  /** A Lean numeral: exact decimal or fraction, parenthesised when not atomic. */
  const lit = (r) => {
    r = rat(r);
    const d = decimal(r);
    if (d !== null) return r.n < 0n ? `(${d})` : d;
    // `-(1 / 3)`, the form `-K` takes when a theorem is applied at `K = 1 / 3`
    return r.n < 0n ? `(-(${-r.n} / ${r.d}))` : `(${r.n} / ${r.d})`;
  };

  // ------------------------------------------------------------- the block language
  // sort: what the block is; fields: what goes in it.
  const F = (n, type, label) => ({ n, type, label: label || n });
  const P = (n, label) => F(n, "payoff", label);
  const C = (n, label) => F(n, "contract", label);
  const N = (n, label) => F(n, "num", label);
  const D = (n, label) => F(n, "date", label || "date");
  const DATES = (n, label) => F(n, "dates", label || "fixing dates");
  const spec = (sort, group, title, fields, extra) => Object.assign({ sort, group, title, fields }, extra);
  const SPEC = Object.assign(Object.create(null), {
    // numbers and prices
    const: spec("payoff", "Numbers and prices", "number", [N("v", "value")]),
    obs: spec("payoff", "Numbers and prices", "price at date", [D("t")]),
    mean: spec("payoff", "Numbers and prices", "average price", [DATES("ts")], { lean: "Payoff.arithmeticMean" }),
    // combine
    add: spec("payoff", "Combine", "add", [P("a", "first"), P("b", "second")], { sym: "+" }),
    sub: spec("payoff", "Combine", "subtract", [P("a", "from"), P("b", "take away")], { sym: "−" }),
    mul: spec("payoff", "Combine", "multiply", [P("a", "first"), P("b", "second")], { sym: "×" }),
    max: spec("payoff", "Combine", "larger of", [P("a", "first"), P("b", "second")]),
    min: spec("payoff", "Combine", "smaller of", [P("a", "first"), P("b", "second")]),
    lt: spec("payoff", "Combine", "1 if below, else 0", [P("a", "this"), P("b", "is below")]),
    pow: spec("payoff", "Combine", "power", [P("a", "of"), F("p", "exp", "exponent")]),
    // options on an amount
    call: spec("payoff", "Options", "call on", [P("u", "amount"), N("k", "strike")]),
    put: spec("payoff", "Options", "put on", [P("u", "amount"), N("k", "strike")]),
    // pay and schedule
    pay: spec("contract", "Pay and schedule", "pay at a date", [D("t"), P("e", "amount")]),
    both: spec("contract", "Pay and schedule", "both", [C("a", "first"), C("b", "second")]),
    scale: spec("contract", "Pay and schedule", "times", [N("c", "units"), C("a", "of")]),
    // ready-made instruments
    zeroCouponBond: spec("contract", "Ready-made", "zero-coupon bond", [D("T")]),
    fixedFlows: spec("contract", "Ready-made", "fixed coupon bond", [F("rows", "rows", "payments")]),
    forward: spec("contract", "Ready-made", "forward", [N("K", "strike"), D("T")]),
    europeanCall: spec("contract", "Ready-made", "European call", [N("K", "strike"), D("T")]),
    europeanPut: spec("contract", "Ready-made", "European put", [N("K", "strike"), D("T")]),
    straddle: spec("contract", "Ready-made", "straddle", [N("K", "strike"), D("T")]),
    strangle: spec("contract", "Ready-made", "strangle", [N("K1", "put strike"), N("K2", "call strike"), D("T")]),
    butterfly: spec("contract", "Ready-made", "butterfly", [N("K", "centre"), N("h", "wing"), D("T")]),
    cappedCall: spec("contract", "Ready-made", "capped call", [N("K1", "strike"), N("K2", "cap strike"), D("T")]),
    boxSpread: spec("contract", "Ready-made", "box spread", [N("K1", "low strike"), N("K2", "high strike"), D("T")]),
    digitalCall: spec("contract", "Ready-made", "digital call", [N("K", "strike"), D("T")]),
    assetOrNothingCall: spec("contract", "Ready-made", "asset-or-nothing call", [N("K", "strike"), D("T")]),
    gapCall: spec("contract", "Ready-made", "gap call", [N("K1", "strike"), N("K2", "trigger"), D("T")]),
    forwardStartCall: spec("contract", "Ready-made", "forward-start call", [N("alpha", "multiple"), D("t1", "strike set on"), D("T")]),
    arithAsianCall: spec("contract", "Ready-made", "Asian call", [N("K", "strike"), D("T"), DATES("ts")]),
    averageStrikeCall: spec("contract", "Ready-made", "average-strike call", [D("T"), DATES("ts")]),
    geomAsianCall: spec("contract", "Ready-made", "geometric Asian call", [N("K", "strike"), D("T"), DATES("ts")]),
    upAndIn: spec("contract", "Ready-made", "up-and-in", [N("B", "barrier"), P("f", "pays"), D("T"), DATES("ts", "also watched on")]),
    upAndOut: spec("contract", "Ready-made", "up-and-out", [N("B", "barrier"), P("f", "pays"), D("T"), DATES("ts", "also watched on")]),
  });

  const DEFAULTS = {
    v: "100", t: "1", T: "1", t1: "0.5", K: "100", k: "100", K1: "90", K2: "110", h: "10",
    c: "2", p: "2", B: "120", alpha: "1", ts: ["0.25", "0.5", "0.75", "1"],
    rows: [["1", "5"], ["2", "5"], ["3", "105"]],
  };
  const fresh = (op) => {
    const node = { o: op };
    for (const f of SPEC[op].fields) {
      if (f.type === "payoff" || f.type === "contract") node[f.n] = null;
      else node[f.n] = JSON.parse(JSON.stringify(DEFAULTS[f.n]));
    }
    if (op === "upAndIn" || op === "upAndOut") node.ts = ["0.25", "0.5", "0.75"];
    return node;
  };

  // ------------------------------------------------------------- validation
  const LIMITS = { depth: 14, nodes: 80, dates: 8, rows: 8 };
  const isDate = (s) => isNum(s) && rat(s).n >= 0n && num(rat(s)) <= 1000;
  const fieldOk = (type, v) => {
    if (type === "num") return isNum(v);
    if (type === "exp") return isNum(v) && rat(v).n >= 0n && num(rat(v)) <= 10;
    if (type === "date") return isDate(v);
    if (type === "dates") return Array.isArray(v) && v.length >= 1 && v.length <= LIMITS.dates && v.every(isDate);
    if (type === "rows")
      return Array.isArray(v) && v.length >= 1 && v.length <= LIMITS.rows &&
        v.every((r) => Array.isArray(r) && r.length === 2 && isDate(r[0]) && isNum(r[1]));
    return false;
  };
  /** A fresh copy of an untrusted tree, keeping only known blocks and fields; throws otherwise. */
  function validate(node, sort, budget = { n: 0 }, depth = 0) {
    if (node === null) return null;
    if (++budget.n > LIMITS.nodes || depth > LIMITS.depth) throw new Error("too large");
    if (typeof node !== "object" || Array.isArray(node) || typeof node.o !== "string") throw new Error("not a block");
    const sp = SPEC[node.o];
    if (!sp || sp.sort !== sort) throw new Error("unknown or misplaced block");
    const out = { o: node.o };
    for (const f of sp.fields) {
      const v = node[f.n];
      if (f.type === "payoff" || f.type === "contract") out[f.n] = validate(v ?? null, f.type, budget, depth + 1);
      else {
        if (!fieldOk(f.type, v)) throw new Error("bad value in " + f.n);
        out[f.n] = JSON.parse(JSON.stringify(v));
      }
    }
    return out;
  }
  const holes = (node) => {
    if (node === null) return 1;
    return SPEC[node.o].fields.reduce((k, f) =>
      k + (f.type === "payoff" || f.type === "contract" ? holes(node[f.n]) : 0), 0);
  };
  const size = (node) => node === null ? 0 : 1 + SPEC[node.o].fields.reduce((k, f) =>
    k + (f.type === "payoff" || f.type === "contract" ? size(node[f.n]) : 0), 0);

  // ------------------------------------------------------------- definitions
  const K = (v) => ({ o: "const", v: typeof v === "string" ? v : show(v) });
  const S = (t) => ({ o: "obs", t });
  const bin = (o, a, b) => ({ o, a, b });
  const pay = (t, e) => ({ o: "pay", t, e });
  const both = (a, b) => ({ o: "both", a, b });
  const scale = (c, a) => ({ o: "scale", c, a });
  // `Payoff.obsMax i t ss`: max(s₁, max(s₂, … t))
  const maxObs = (ts) => ts.slice(1).reduceRight((m, t) => bin("max", S(t), m), S(ts[0]));

  /** One level of "what is inside": the library's definition of a ready-made block. */
  function open(node) {
    const { K: k, T, K1, K2, ts } = node;
    const call = (x) => ({ o: "europeanCall", K: x, T });
    const put = (x) => ({ o: "europeanPut", K: x, T });
    switch (node.o) {
      case "call": return bin("max", bin("sub", node.u, K(node.k)), K("0"));
      case "put": return bin("max", bin("sub", K(node.k), node.u), K("0"));
      case "mean": return bin("mul", K(show(Q(1n, BigInt(node.ts.length)))),
        node.ts.reduceRight((acc, t) => bin("add", S(t), acc), K("0")));
      case "zeroCouponBond": return pay(T, K("1"));
      case "forward": return pay(T, bin("sub", S(T), K(k)));
      case "europeanCall": return pay(T, { o: "call", u: S(T), k });
      case "europeanPut": return pay(T, { o: "put", u: S(T), k });
      case "digitalCall": return pay(T, bin("lt", K(k), S(T)));
      case "assetOrNothingCall": return pay(T, bin("mul", S(T), bin("lt", K(k), S(T))));
      case "gapCall": return pay(T, bin("mul", bin("sub", S(T), K(K1)), bin("lt", K(K2), S(T))));
      case "straddle": return both(call(k), put(k));
      case "strangle": return both(put(K1), call(K2));
      case "butterfly": return both(both(call(show(sub(rat(k), rat(node.h)))), call(show(add(rat(k), rat(node.h))))),
        scale("-2", call(k)));
      case "cappedCall": return both(call(K1), scale("-1", call(K2)));
      case "boxSpread": return both({ o: "cappedCall", K1, K2, T }, both(put(K2), scale("-1", put(K1))));
      case "forwardStartCall": return pay(T, bin("max", bin("sub", S(T), bin("mul", K(node.alpha), S(node.t1))), K("0")));
      case "arithAsianCall": return pay(T, bin("max", bin("sub", { o: "mean", ts }, K(k)), K("0")));
      case "averageStrikeCall": return pay(T, bin("max", bin("sub", S(T), { o: "mean", ts }), K("0")));
      case "geomAsianCall": return pay(T, bin("max", bin("sub", {
        o: "pow", a: ts.reduceRight((acc, t) => bin("mul", S(t), acc), K("1")), p: show(Q(1n, BigInt(ts.length))),
      }, K(k)), K("0")));
      case "upAndIn": return pay(T, bin("mul", bin("sub", K("1"), bin("lt", maxObs([T, ...ts]), K(node.B))), node.f));
      case "upAndOut": return pay(T, bin("mul", bin("lt", maxObs([T, ...ts]), K(node.B)), node.f));
      case "fixedFlows": return node.rows.map(([t, c]) => pay(t, K(c))).reduce((a, b) => both(a, b));
      default: return null;
    }
  }
  /** The tree with every ready-made block and abbreviation replaced by constructors. */
  function raw(node) {
    if (node === null) throw new Error("open slot");
    const o = open(node);
    if (o) return raw(o);
    const out = { o: node.o };
    for (const f of SPEC[node.o].fields)
      out[f.n] = f.type === "payoff" || f.type === "contract" ? raw(node[f.n]) : node[f.n];
    return out;
  }

  // ------------------------------------------------------------- semantics
  /** The legs of a contract: what `pathPV` adds up, as (units, date, amount). */
  function legs(c, coef = ONE) {
    if (c.o === "pay") return [{ coef, t: c.t, e: c.e }];
    if (c.o === "both") return legs(c.a, coef).concat(legs(c.b, coef));
    if (c.o === "scale") return legs(c.a, mul(coef, rat(c.c)));
    throw new Error("not raw");
  }
  const obsDates = (e, out = new Set()) => {
    if (e.o === "obs") out.add(show(rat(e.t)));
    for (const f of SPEC[e.o].fields) if (f.type === "payoff") obsDates(e[f.n], out);
    return out;
  };
  /** Value of a raw payoff (floating point, for drawing only). `s` maps a date to a price. */
  function evalF(e, s) {
    switch (e.o) {
      case "const": return num(rat(e.v));
      case "obs": return s(num(rat(e.t)));
      case "add": return evalF(e.a, s) + evalF(e.b, s);
      case "sub": return evalF(e.a, s) - evalF(e.b, s);
      case "mul": return evalF(e.a, s) * evalF(e.b, s);
      case "max": return Math.max(evalF(e.a, s), evalF(e.b, s));
      case "min": return Math.min(evalF(e.a, s), evalF(e.b, s));
      case "lt": return evalF(e.a, s) < evalF(e.b, s) ? 1 : 0;
      case "pow": return Math.pow(evalF(e.a, s), num(rat(e.p)));
      default: throw new Error("not raw");
    }
  }
  /** Value of a raw payoff in exact arithmetic (no power). */
  function evalQ(e, s) {
    switch (e.o) {
      case "const": return rat(e.v);
      case "obs": return s(e.t);
      case "add": return add(evalQ(e.a, s), evalQ(e.b, s));
      case "sub": return sub(evalQ(e.a, s), evalQ(e.b, s));
      case "mul": return mul(evalQ(e.a, s), evalQ(e.b, s));
      case "max": { const a = evalQ(e.a, s), b = evalQ(e.b, s); return cmp(a, b) >= 0 ? a : b; }
      case "min": { const a = evalQ(e.a, s), b = evalQ(e.b, s); return cmp(a, b) <= 0 ? a : b; }
      case "lt": return cmp(evalQ(e.a, s), evalQ(e.b, s)) < 0 ? ONE : ZERO;
      default: throw new Error("no exact value");
    }
  }
  function cashflows(product, s) {
    return legs(raw(product)).map((l) => ({ t: num(rat(l.t)), amount: num(l.coef) * evalF(l.e, s) }));
  }

  /** The single payment a product amounts to, if it pays and observes at one date only. */
  function oneDate(product) {
    const ls = legs(raw(product));
    const T = show(rat(ls[0].t));
    for (const l of ls) {
      if (show(rat(l.t)) !== T) return { ok: false, why: "it pays on more than one date" };
      for (const t of obsDates(l.e)) if (t !== T) return { ok: false, why: "it looks at the price on a date other than the payment date" };
    }
    const terms = ls.map((l) => cmp(l.coef, ONE) === 0 ? l.e : bin("mul", K(l.coef), l.e));
    return { ok: true, T: ls[0].t, amount: terms.reduce((a, b) => bin("add", a, b)), legs: ls };
  }

  /** Is a raw payoff in `Payoff.IsPiecewiseLinear T`? The reason when it is not. */
  function linearity(e, T) {
    switch (e.o) {
      case "const": return null;
      case "obs": return cmp(rat(e.t), rat(T)) === 0 ? null : "it looks at the price on another date";
      case "add": case "sub": case "max": case "min": return linearity(e.a, T) || linearity(e.b, T);
      case "mul":
        if (e.a.o === "const") return linearity(e.b, T);
        if (e.b.o === "const") return linearity(e.a, T);
        return "it multiplies two amounts that both depend on blocks, and the compiler only multiplies by a plain number";
      case "lt": return "it has a jump (a “1 if below” block), so the payoff is not continuous";
      case "pow": return "it takes a power of an amount, so the payoff is not made of straight lines";
      default: return "unknown block";
    }
  }

  // ------------------------------------------------------------- the compiler (port)
  const H = (a, b, calls) => ({ a, b, calls });
  const hAdd = (x, y) => H(add(x.a, y.a), add(x.b, y.b), x.calls.concat(y.calls));
  const hSmul = (c, x) => H(mul(c, x.a), mul(c, x.b), x.calls.map(([k, w]) => [k, mul(c, w)]));
  const hSub = (x, y) => hAdd(x, hSmul(neg(ONE), y));
  const affinePos = (a, b) => {
    if (cmp(b, ZERO) < 0) return H(a, b, [[div(neg(a), b), neg(b)]]);
    if (cmp(ZERO, b) < 0) return H(ZERO, ZERO, [[div(neg(a), b), b]]);
    return H(cmp(a, ZERO) >= 0 ? a : ZERO, ZERO, []);
  };
  const tail = (k, h) => H(ZERO, ZERO, [
    [k, h.calls.reduce((s, [q, w]) => cmp(q, k) < 0 ? add(s, w) : s, h.b)],
    ...h.calls.map(([q, w]) => [q, cmp(q, k) < 0 ? ZERO : w]),
  ]);
  const posAux = (a, b, list, i = 0) => {
    if (i === list.length) return affinePos(a, b);
    const [k, w] = list[i];
    const a2 = sub(a, mul(w, k)), b2 = add(b, w);
    if (cmp(k, ZERO) < 0) return posAux(a2, b2, list, i + 1);
    return hAdd(affinePos(a, b), tail(k, hSub(posAux(a2, b2, list, i + 1), affinePos(a, b))));
  };
  function compile(e, T, stats = { kinks: 0, cases: 0 }) {
    const go = (x) => {
      switch (x.o) {
        case "const": return H(rat(x.v), ZERO, []);
        case "obs": return cmp(rat(x.t), rat(T)) === 0 ? H(ZERO, ONE, []) : H(ZERO, ZERO, []);
        case "add": return hAdd(go(x.a), go(x.b));
        case "sub": return hSub(go(x.a), go(x.b));
        case "max": return sup(go(x.a), go(x.b));
        case "min": { const f = go(x.a), g = go(x.b); return hSub(hAdd(f, g), sup(f, g)); }
        case "mul":
          if (x.a.o === "const") return hSmul(rat(x.a.v), go(x.b));
          if (x.b.o === "const") return hSmul(rat(x.b.v), go(x.a));
          return H(ZERO, ZERO, []);
        default: return H(ZERO, ZERO, []);
      }
    };
    const sup = (f, g) => {
      const d = hSub(g, f);
      stats.cases++;
      stats.kinks = Math.max(stats.kinks, d.calls.length);
      (stats.lengths ||= new Set()).add(d.calls.length);
      // the Lean sorts by strike with a stable merge sort
      const sorted = d.calls.slice().sort((p, q) => cmp(p[0], q[0]));
      return hAdd(f, posAux(d.a, d.b, sorted));
    };
    return go(e);
  }
  const insertCall = (p, list) => {
    if (!list.length) return [p];
    const [q, ...rest] = list;
    const c = cmp(p[0], q[0]);
    if (c < 0) return [p, ...list];
    if (c === 0) return [[q[0], add(q[1], p[1])], ...rest];
    return [q, ...insertCall(p, rest)];
  };
  const normalize = (h) => H(h.a, h.b,
    h.calls.reduceRight((acc, p) => insertCall(p, acc), []).filter(([, w]) => w.n !== 0n));
  const hEval = (h, s) => h.calls.reduce((v, [k, w]) => add(v, mul(w, cmp(s, k) > 0 ? sub(s, k) : ZERO)),
    add(h.a, mul(h.b, s)));
  /** The hedge of a product, or why there is none. */
  function hedge(product) {
    const one = oneDate(product);
    if (!one.ok) return { ok: false, why: one.why };
    const why = linearity(one.amount, one.T);
    if (why) return { ok: false, why };
    const stats = { kinks: 0, cases: 0 };
    const h = normalize(compile(one.amount, one.T, stats));
    // Lean recomputes the compiler by rewriting; only ask for that where it is cheap.
    // the halves of a list are sorted by the same lemmas
    const need = new Set();
    const split = (n) => { if (n >= 3) { need.add(n); split(Math.ceil(n / 2)); split(Math.floor(n / 2)); } };
    (stats.lengths || []).forEach(split);
    return { ok: true, T: one.T, amount: one.amount, hedge: h, sorts: [...need].sort((a, b) => a - b),
      cheap: stats.cases <= 6 && stats.kinks <= 7 };
  }

  // ------------------------------------------------------------- exact piecewise-linear functions
  // On the whole line: breakpoints xs, and pieces[i] = [a, b] (a + b x) between xs[i-1] and xs[i].
  const plAt = (f, x) => {
    let i = 0;
    while (i < f.xs.length && cmp(x, f.xs[i]) > 0) i++;
    const [a, b] = f.pieces[i];
    return add(a, mul(b, x));
  };
  const sample = (xs, i) => {
    if (!xs.length) return ZERO;
    if (i === 0) return sub(xs[0], ONE);
    if (i === xs.length) return add(xs[i - 1], ONE);
    return div(add(xs[i - 1], xs[i]), Q(2n));
  };
  const pieceAt = (f, x) => { let i = 0; while (i < f.xs.length && cmp(x, f.xs[i]) > 0) i++; return f.pieces[i]; };
  const merge = (xs) => xs.slice().sort(cmp).filter((x, i, a) => i === 0 || cmp(x, a[i - 1]) !== 0);
  const zip = (f, g, xs, op) => ({ xs, pieces: Array.from({ length: xs.length + 1 }, (_, i) => {
    const m = sample(xs, i);
    return op(pieceAt(f, m), pieceAt(g, m), m);
  }) });
  function pl(e) {
    switch (e.o) {
      case "const": return { xs: [], pieces: [[rat(e.v), ZERO]] };
      case "obs": return { xs: [], pieces: [[ZERO, ONE]] };
      default: {
        const f = pl(e.a), g = pl(e.b);
        let xs = merge(f.xs.concat(g.xs));
        const lin = (p, q, s) => [add(p[0], mul(s, q[0])), add(p[1], mul(s, q[1]))];
        if (e.o === "add") return zip(f, g, xs, (p, q) => lin(p, q, ONE));
        if (e.o === "sub") return zip(f, g, xs, (p, q) => lin(p, q, neg(ONE)));
        if (e.o === "mul") {
          const c = rat((e.a.o === "const" ? e.a : e.b).v), h = e.a.o === "const" ? g : f;
          return { xs: h.xs, pieces: h.pieces.map(([a, b]) => [mul(c, a), mul(c, b)]) };
        }
        const cross = [];
        for (let i = 0; i <= xs.length; i++) {
          const m = sample(xs, i), p = pieceAt(f, m), q = pieceAt(g, m), db = sub(p[1], q[1]);
          if (db.n === 0n) continue;
          const x = div(sub(q[0], p[0]), db);
          if ((i === 0 || cmp(x, xs[i - 1]) > 0) && (i === xs.length || cmp(x, xs[i]) < 0)) cross.push(x);
        }
        xs = merge(xs.concat(cross));
        const want = e.o === "max" ? 1 : -1;
        return zip(f, g, xs, (p, q, m) =>
          cmp(add(p[0], mul(p[1], m)), add(q[0], mul(q[1], m))) * want >= 0 ? p : q);
      }
    }
  }
  /** A price at which two piecewise-linear payoffs differ, or null. */
  function difference(f, g) {
    const xs = merge(f.xs.concat(g.xs));
    const tries = xs.slice();
    for (let i = 0; i <= xs.length; i++) {
      const m = sample(xs, i);
      tries.push(m, add(m, Q(1n, 7n)));
    }
    return tries.find((x) => cmp(plAt(f, x), plAt(g, x)) !== 0) ?? null;
  }

  // ------------------------------------------------------------- writing Lean
  const WIDTH = 100;
  // A document is a string or {h: head, a: [documents]}: an application, broken if too long.
  const app = (h, ...a) => ({ h, a });
  const flat = (d) => typeof d === "string" ? d : [d.h, ...d.a.map((x) => paren(x))].join(" ");
  const paren = (d) => typeof d === "string" ? d : `(${flat(d)})`;
  function layout(d, indent, room = WIDTH - 2) {
    const one = flat(d);
    if (typeof d === "string" || indent + one.length <= room) return one;
    const pad = " ".repeat(indent + 2);
    return d.h + d.a.map((x) => "\n" + pad + (typeof x === "string" ? x
      : "(" + layout(x, indent + 3, room - 1) + ")")).join("");
  }
  const block = (d, indent = 2) => " ".repeat(indent) + layout(d, indent);
  const dates = (ts) => "![" + ts.map((t, i) => i ? lit(t) : `(${lit(t)} : ℝ≥0)`).join(", ") + "]";
  const list = (ts) => "[" + ts.map(lit).join(", ") + "]";

  const byIndex = (vs) => (vs.length > 1 ? "(fun i ↦ " : "(fun _ ↦ ") +
    vs.slice(0, -1).map((v, i) => `if i = ${i} then ${lit(v)} else `).join("") + lit(vs[vs.length - 1]) + ")";

  /** A block tree as a Lean term. */
  function term(x) {
    const o = x.o;
    switch (o) {
      case "const": return app(".const", lit(x.v));
      case "obs": return app(".obs", "()", lit(x.t));
      case "mean": return app("Payoff.arithmeticMean", "()", dates(x.ts));
      case "add": case "sub": case "mul": case "max": case "min": return app("." + o, term(x.a), term(x.b));
      case "lt": return app(".indicatorLt", term(x.a), term(x.b));
      case "pow": return app(".rpow", term(x.a), lit(x.p));
      case "call": case "put": return app("." + o, term(x.u), lit(x.k));
      case "pay": return app(".pay", lit(x.t), term(x.e));
      case "both": return app(".both", term(x.a), term(x.b));
      case "scale": return app(".scale", lit(x.c), term(x.a));
      case "zeroCouponBond": return app("zeroCouponBond", lit(x.T));
      case "forward": case "europeanCall": case "europeanPut": case "straddle": case "digitalCall":
      case "assetOrNothingCall": return app(o, lit(x.K), lit(x.T));
      case "strangle": case "cappedCall": case "boxSpread": case "gapCall":
        return app(o, lit(x.K1), lit(x.K2), lit(x.T));
      case "butterfly": return app(o, lit(x.K), lit(x.h), lit(x.T));
      case "forwardStartCall": return app(o, lit(x.alpha), lit(x.t1), lit(x.T));
      case "arithAsianCall": case "geomAsianCall": return app(o, lit(x.K), lit(x.T), dates(x.ts));
      case "averageStrikeCall": return app(o, lit(x.T), dates(x.ts));
      case "upAndIn": case "upAndOut": return app(o, lit(x.B), term(x.f), "()", lit(x.T), list(x.ts));
      case "fixedFlows": return app("fixedFlows", byIndex(x.rows.map((r) => r[0])),
        byIndex(x.rows.map((r) => r[1])), String(x.rows.length));
      default: throw new Error("no Lean for " + o);
    }
  }
  // ------------------------------------------------------------- expressions over a scenario
  // prec: 0 sum, 1 product, 2 application argument
  function expr(e, prec = 0) {
    const wrap = (s, p) => p < prec ? `(${s})` : s;
    switch (e.o) {
      case "const": return lit(e.v);
      case "obs": return wrap(`s () ${lit(e.t)}`, 1);
      case "add": return wrap(`${expr(e.a, 0)} + ${expr(e.b, 1)}`, 0);
      case "sub": return wrap(`${expr(e.a, 0)} - ${expr(e.b, 1)}`, 0);
      case "mul": return wrap(`${expr(e.a, 1)} * ${expr(e.b, 2)}`, 1);
      case "max": case "min": return wrap(`${e.o} ${expr(e.a, 2)} ${expr(e.b, 2)}`, 1);
      // without the type, a comparison of two numerals would be read in `Float`
      case "lt": return `(if (${expr(e.a)} : ℝ) < ${expr(e.b)} then (1 : ℝ) else 0)`;
      case "pow": return wrap(`${expr(e.a, 2)} ^ (((${lit(e.p)} : ℝ≥0) : ℝ))`, 1);
      default: throw new Error("not raw");
    }
  }
  const sumExpr = (ls) => ls.map((l) => {
    const body = `D ${lit(l.t)} * ${expr(l.e, 2)}`;
    return cmp(l.coef, ONE) === 0 ? body : `${lit(l.coef)} * (${body})`;
  });

  /** Names to unfold so that `simp only` can compute what a tree pays. */
  function defsOf(node, out = new Set()) {
    const add_ = (...n) => n.forEach((x) => out.add(x));
    switch (node.o) {
      case "pay": add_("Contract.pathPV_pay"); break;
      case "both": add_("Contract.pathPV_both"); break;
      case "scale": add_("Contract.pathPV_scale"); break;
      case "call": add_("Payoff.call"); break;
      case "put": add_("Payoff.put"); break;
      case "mean": add_("Payoff.arithmeticMean", "Payoff.fixingSum", "List.ofFn_succ", "List.ofFn_zero",
        "Matrix.cons_val_zero", "Matrix.cons_val_succ"); break;
      case "europeanCall": add_("europeanCall", "europeanCallPayoff"); break;
      case "europeanPut": add_("europeanPut", "europeanPutPayoff"); break;
      case "upAndIn": add_("upAndIn", "upAndInPayoff", "Payoff.obsMax"); break;
      case "upAndOut": add_("upAndOut", "upAndOutPayoff", "Payoff.obsMax"); break;
      case "geomAsianCall": add_("geomAsianCall", "Payoff.obsProd", "List.ofFn_succ", "List.ofFn_zero",
        "Matrix.cons_val_zero", "Matrix.cons_val_succ"); break;
      case "fixedFlows": add_("pathPV_fixedFlows", "Finset.sum_range_succ", "Finset.sum_range_zero",
        "zero_add"); break;
      case "const": case "obs": case "add": case "sub": case "mul": case "max": case "min": case "lt": case "pow": break;
      default: add_(node.o);
    }
    // what the definition itself is made of
    if (!["call", "put", "mean", "europeanCall", "europeanPut", "upAndIn", "upAndOut", "geomAsianCall", "fixedFlows"].includes(node.o)) {
      const inner = open(node);
      if (inner) defsOf(inner, out);
    } else if (["europeanCall", "europeanPut", "upAndIn", "upAndOut", "geomAsianCall"].includes(node.o)) {
      add_("Contract.pathPV_pay");
    }
    if (node.o === "arithAsianCall" || node.o === "averageStrikeCall") add_("Payoff.arithmeticMean");
    for (const f of SPEC[node.o].fields)
      if (f.type === "payoff" || f.type === "contract") defsOf(node[f.n], out);
    return out;
  }
  // What is left after unfolding. `dsimp +instances` first: the `if` of an indicator carries a
  // decision procedure that still names `Payoff.eval`, and `ring` would take it for another term.
  const finish = (pad) => `\n${pad}all_goals try dsimp +instances only [Payoff.eval]\n` +
    `${pad}all_goals first | rfl | ring1 | (ac_rfl; done) | (split_ifs <;> ring1) | (norm_num <;> ring_nf)`;

  // Both sides are unfolded as written: a simproc that multiplied two numerals out on one side
  // only would leave the sides different.
  const asWritten = (items, indent) => " ".repeat(indent) + "set_option simprocs false in\n" +
    wrapList("simp only ", items, indent);

  const wrapList = (head, items, indent) => {
    const lines = [];
    let cur = " ".repeat(indent) + head + "[";
    items.forEach((it, i) => {
      const piece = it + (i < items.length - 1 ? ", " : "]");
      if (cur.length + piece.trimEnd().length > WIDTH - 6) { lines.push(cur.trimEnd()); cur = " ".repeat(indent + 4); }
      cur += piece;
    });
    lines.push(cur);
    return lines.join("\n");
  };
  const wrapSum = (terms, indent) => {
    const lines = [];
    let cur = " ".repeat(indent);
    terms.forEach((t, i) => {
      const piece = (i ? "+ " : "") + t + " ";
      if (cur.trim() && cur.length + piece.length > WIDTH) { lines.push(cur.trimEnd()); cur = " ".repeat(indent + 2); }
      cur += piece;
    });
    lines.push(cur.trimEnd());
    return lines.join("\n");
  };
  const usesOp = (node, ops) => ops.includes(node.o) ||
    SPEC[node.o].fields.some((f) => (f.type === "payoff" || f.type === "contract") && usesOp(node[f.n], ops));

  const fixedDated = (c) => {
    if (c.o === "fixedFlows") return "payFlows_fixedDated _ _ _";
    if (c.o === "both") return `And.intro ${paren_(fixedDated(c.a))} ${paren_(fixedDated(c.b))}`;
    if (c.o === "scale") return fixedDated(c.a);
    if (["straddle", "strangle", "butterfly", "cappedCall", "boxSpread"].includes(c.o)) return fixedDated(open(c));
    return "True.intro";
  };
  const paren_ = (s) => s.includes(" ") ? `(${s})` : s;

  const plProof = (e) => {
    switch (e.o) {
      case "const": return app(".const", lit(e.v));
      case "obs": return ".obs";
      case "add": case "sub": case "max": case "min": return app("." + e.o, plProof(e.a), plProof(e.b));
      case "mul": return e.a.o === "const" ? app(".constMul", lit(e.a.v), plProof(e.b))
        : app(".mulConst", lit(e.b.v), plProof(e.a));
      default: throw new Error("not piecewise linear");
    }
  };
  const hedgeLit = (h) => `⟨${lit(h.a)}, ${lit(h.b)}, [${h.calls.map(([k, w]) => `(${lit(k)}, ${lit(w)})`).join(", ")}]⟩`;
  const COMPILER = ["Payoff.staticHedge", "Payoff.constOf", "StaticHedge.sup", "StaticHedge.inf", "StaticHedge.sub",
    "StaticHedge.add", "StaticHedge.smul", "StaticHedge.posPart", "StaticHedge.sortKinks", "List.mergeSort_nil",
    "List.mergeSort_singleton", "List.mergeSort_pair", "List.nil_merge", "List.merge_right",
    "List.cons_merge_cons", "StaticHedge.kinkLE", "StaticHedge.posAux", "StaticHedge.affinePos",
    "StaticHedge.tail", "StaticHedge.normalize", "insertCall"];
  // The body of `List.mergeSort` is not visible to a proof, so a list of three or more strikes is
  // split in halves by `List.mergeSort_append`.
  const sortLemma = (n) => {
    const v = "abcdefg".slice(0, n).split(""), half = Math.ceil(n / 2);
    const l = `[${v.slice(0, half).join(", ")}]`, r = `[${v.slice(half).join(", ")}]`;
    return `theorem sort${n} {α : Type*} (le : α → α → Bool) (${v.join(" ")} : α) :\n` +
      `    [${v.join(", ")}].mergeSort le = List.merge (${l}.mergeSort le) (${r}.mergeSort le) le :=\n` +
      `  List.mergeSort_append ${l} ${r} (by simp) (by simp)`;
  };

  /** Break the lines of a statement that are still longer than Mathlib allows. */
  const fold = (text) => text.split("\n").map((line) => {
    const out = [];
    const indent = line.length - line.trimStart().length;
    while (line.length > WIDTH) {
      const cut = line.lastIndexOf(" ", WIDTH);
      if (cut <= indent + 4) break;
      out.push(line.slice(0, cut));
      line = " ".repeat(indent + 4) + line.slice(cut + 1);
    }
    out.push(line);
    return out.join("\n");
  }).join("\n");

  // ------------------------------------------------------------- what is proved about a product
  const MARKET = "{Ω : Type*} {mΩ : MeasurableSpace Ω}";
  const BS = "{Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω} [IsProbabilityMeasure Q]";

  /**
   * The theorems of the library that apply to this product.
   * Each: {id, title, says, needs, uses: [names], lean}; and `not`: {title, why}.
   * Every condition here is read from the block tree.
   */
  function claims(product) {
    if (holes(product)) throw new Error("open slot");
    const yes = [], no = [];
    const claim = (id, title, says, needs, uses, lean) => yes.push({ id, title, says, needs, uses, lean: fold(lean) });
    const refuse = (title, why) => no.push({ title, why });
    const r = raw(product);
    const ls = legs(r);
    const P_ = "product";

    // what it pays
    const defs = [...defsOf(product)];
    const irregular = usesOp(product, ["mean", "geomAsianCall", "arithAsianCall", "averageStrikeCall", "fixedFlows"]);
    if (!irregular) {
      claim("pays", "What it pays, along every price path",
        "For every price path and every discount function, the present value is the sum written in the statement: the discount factor of each date times the amount paid then.",
        [], ["Contract.pathPV_pay", "Contract.pathPV_both", "Contract.pathPV_scale"],
        `theorem pays (D : ℝ≥0 → ℝ) (s : Scenario Unit) :\n    product.pathPV D s =\n${wrapSum(sumExpr(ls), 6)} := by\n` +
        asWritten(["product", ...defs, "Payoff.eval"], 2) + finish("  "));
    } else if (product.o === "fixedFlows") {
      claim("pays", "What it pays, along every price path",
        "The present value is the sum of the discounted coupons.", [], ["pathPV_fixedFlows"],
        `theorem pays (D : ℝ≥0 → ℝ) (s : Scenario Unit) :\n    product.pathPV D s =\n${wrapSum(sumExpr(ls), 6)} := by\n` +
        `  rw [product, pathPV_fixedFlows]\n` +
        `  norm_num [Finset.sum_range_succ]` + finish("  "));
    }

    claim("fixed", "Every payment date is fixed in advance",
      "The dates of the payments do not depend on the price path.", [], ["Contract.FixedDated"],
      `theorem fixedDated : product.FixedDated :=\n  ${fixedDated(product)}`);
    claim("reads", "It depends only on the dates it names",
      "Two price paths that agree on the dates the product looks at, and two discount functions that agree on its payment dates, give the same present value.",
      ["the two paths and the two discount functions agree where the product looks"], ["Contract.pathPV_congr"],
      `theorem readsOnly {D D' : ℝ≥0 → ℝ} {s s' : Scenario Unit}\n    (hD : ∀ t ∈ ${P_}.dates, D t = D' t)\n    (hs : ∀ p ∈ product.obsList, s p.1 p.2 = s' p.1 p.2) :\n    product.pathPV D s = product.pathPV D' s' :=\n  product.pathPV_congr fixedDated hD hs`);
    claim("bounded", "It has a finite value when prices are bounded",
      "If every price is measurable and bounded, the discounted payoff can be integrated.",
      ["a finite measure", "bounded, measurable prices"], ["Contract.integrable_pathPV_of_bounded"],
      `theorem integrable_of_bounded {Ω : Type*} {mΩ : MeasurableSpace Ω} {Q : Measure Ω}\n    [IsFiniteMeasure Q] (D : ℝ≥0 → ℝ) {X : Unit → ℝ≥0 → Ω → ℝ} (hXm : ∀ i t, Measurable (X i t))\n    (hXb : ∀ i t, ∃ C, ∀ ω, |X i t ω| ≤ C) :\n    Integrable (fun ω ↦ product.pathPV D (fun i t ↦ X i t ω)) Q :=\n  Contract.integrable_pathPV_of_bounded D hXm hXb fixedDated`);
    claim("martingale", "Its expected value is a martingale",
      "The expected discounted payoff, given what is known at time t, is a martingale in t.",
      ["a filtration on which the measure is sigma-finite"], ["Contract.value_process_martingale"],
      `theorem expected_martingale ${MARKET} {Q : Measure Ω}\n    {𝓕 : Filtration ℝ≥0 mΩ} [SigmaFiniteFiltration Q 𝓕] (D : ℝ≥0 → Ω → ℝ)\n    (X : Unit → ℝ≥0 → Ω → ℝ) :\n    Martingale (fun t ↦ Q[fun ω ↦ product.pathPV (fun u ↦ D u ω) (scenarioAt X ω) | 𝓕 t]) 𝓕 Q :=\n  Contract.value_process_martingale D X product`);

    // static hedge
    const h = hedge(product);
    if (!h.ok) refuse("Static hedge by bonds, forwards and calls", `The compiler theorem does not cover this product: ${h.why}.`);
    else {
      const T = lit(h.T);
      const direct = product.o === "pay" && key(product.e) === key(h.amount);
      claim("equivPay", "It is one payment on one date",
        "All legs pay on the same date, so together they are one payment of the combined amount.", [],
        ["Contract.pathPV_both", "Contract.pathPV_scale"],
        `/-- The combined amount paid at date ${show(rat(h.T))}. -/\nnoncomputable def amount : Payoff Unit :=\n${block(term(h.amount))}\n\n` +
        `theorem equiv_pay : product ≈ Contract.pay ${T} amount := fun D s ↦ by\n` +
        (direct ? "  exact rfl" :
          asWritten([...new Set(["product", "amount", ...defs, "Contract.pathPV_pay", "Payoff.eval"])], 2) + finish("  ")));
      claim("hedge", "A fixed position in bonds, forwards and calls pays the same",
        "Buy the position the compiler returns and hold it. On every path where the price at the payment date is not negative, it pays what the product pays.",
        ["the price at the payment date is not negative"], ["Contracts.Payoff.IsPiecewiseLinear.pathPV_staticHedge"],
        `theorem amount_piecewiseLinear : amount.IsPiecewiseLinear ${T} :=\n${block(plProof(h.amount))}\n\n` +
        `theorem hedge_replicates (D : ℝ≥0 → ℝ) (s : Scenario Unit) (hs : 0 ≤ s () ${T}) :\n    ((amount.staticHedge ${T}).contract ${T}).pathPV D s = product.pathPV D s :=\n` +
        `  (amount_piecewiseLinear.pathPV_staticHedge D s hs).trans (equiv_pay D s).symm`);
      if (h.cheap) claim("compiled", "The position, in numbers",
        "The statement: the library’s compiler, applied to this amount, returns the position drawn under “Hedge”.", [],
        ["Contracts.StaticHedge.normalize", "Contracts.Payoff.staticHedge"],
        h.sorts.map((n) => sortLemma(n) + "\n\n").join("") +
        `theorem compiled_hedge : (amount.staticHedge ${T}).normalize =\n    ${hedgeLit(h.hedge)} := by\n` +
        wrapList("norm_num ", ["amount", ...h.sorts.map((n) => "sort" + n), ...COMPILER], 2));
      else refuse("The position written in numbers", "The hedge theorem applies, but this payoff has too many nested “larger of” and “smaller of” blocks for the page to ask Lean to redo the compiler step by step. The numbers under “Hedge” come from the page only.");
      claim("value", "Same value in every model",
        "In any model whose price is never negative on the payment date, the product and the position have the same value.",
        ["a price that is never negative on the payment date"],
        ["Contracts.Contract.value_pay_eq_value_staticHedge", "Contracts.Contract.value_eq_of_equiv"],
        `theorem value_eq_hedge ${MARKET} (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)\n    (X : Unit → ℝ≥0 → Ω → ℝ) (hX : ∀ ω, 0 ≤ X () ${T} ω) :\n    product.value Q D X = ((amount.staticHedge ${T}).contract ${T}).value Q D X :=\n` +
        `  (Contract.value_eq_of_equiv equiv_pay Q D X).trans\n    (Contract.value_pay_eq_value_staticHedge D X amount_piecewiseLinear hX)`);
      claim("price", "Its price is read from the call prices",
        "Under a pricing measure, with a numeraire that is not random, the price is the bond amount discounted, plus the forward amount times the price of the asset, plus the weighted call prices.",
        ["a market and a pricing measure", "a numeraire that is not random", "a price that is never negative on the payment date"],
        ["Market.IsPricingMeasure.price_pay_eq_smile", "Market.price_eq_of_equiv"],
        `theorem price_by_calls ${MARKET} {M : Market Unit Ω} {Q : Measure Ω}\n    {f : ℝ≥0 → ℝ} (hQ : M.IsPricingMeasure ${T} Q) (hf : ∀ t ω, M.numeraire t ω = f t)\n    (hpos : ∀ ω, 0 ≤ M.asset () ${T} ω) :\n    M.price Q product = (amount.staticHedge ${T}).bondAmount * (f 0 / f ${T})\n      + (amount.staticHedge ${T}).forwardAmount * M.price Q (.pay ${T} (.obs () ${T}))\n      + ((amount.staticHedge ${T}).calls.map fun p ↦ p.2 * M.price Q (europeanCall p.1 ${T})).sum :=\n` +
        `  (M.price_eq_of_equiv Q equiv_pay).trans (hQ.price_pay_eq_smile hf amount_piecewiseLinear hpos)`);
    }

    // identities of named instruments
    const x = product;
    const eq = (id, title, says, needs, uses, stmt, proof) =>
      claim(id, title, says, needs, uses, `theorem ${id} : product ≈\n    ${stmt} :=\n  ${proof}`);
    const t = x.T !== undefined ? lit(x.T) : "";
    if (x.o === "europeanCall") {
      eq("call_eq_put_add_forward", "Put-call parity", "The call pays what the put and the forward at the same strike pay together.", [],
        ["Contracts.mk_europeanCall"],
        `(europeanPut ${lit(x.K)} ${t}).both (forward ${lit(x.K)} ${t})`, `Contract.Static.mk_eq_mk.1 (mk_europeanCall ${lit(x.K)} ${t})`);
      if (cmp(rat(x.K), ZERO) > 0)
        eq("call_eq_digitals", "A call is two digitals", "The call is an asset-or-nothing call less the strike in cash-or-nothing calls.", [],
          ["Contracts.europeanCall_equiv_assetOrNothing_sub_digital"],
          `(assetOrNothingCall ${lit(x.K)} ${t}).both ((digitalCall ${lit(x.K)} ${t}).scale (-${lit(x.K)}))`,
          `europeanCall_equiv_assetOrNothing_sub_digital ${lit(x.K)} ${t}`);
    } else if (x.o === "pay" && isCallPattern(x.e)) {
      const u = isCallPattern(x.e);
      eq("parity_on_amount", "Put-call parity on this amount", "The call on the amount pays what the put on it pays, plus the amount less the strike.", [],
        ["Contracts.Contract.pay_call_equiv"],
        `(Contract.pay ${lit(x.t)} (Payoff.put ${paren(term(u.u))} ${lit(u.k)})).both\n      (.pay ${lit(x.t)} (.sub ${paren(term(u.u))} (.const ${lit(u.k)})))`,
        `Contract.pay_call_equiv ${lit(x.t)} ${paren(term(u.u))} ${lit(u.k)}`);
    } else refuse("Put-call parity", "It is stated for a product that is one call: a European call, or one payment of a “call on” block.");
    if (x.o === "straddle") eq("straddle_pays_distance", "A straddle pays the distance to its strike", "It pays how far the price ends from the strike, up or down.", [],
      ["Contracts.straddle_equiv"],
      `.pay ${t} (.max (.sub (.obs () ${t}) (.const ${lit(x.K)})) (.sub (.const ${lit(x.K)}) (.obs () ${t})))`,
      `straddle_equiv ${lit(x.K)} ${t}`);
    if (x.o === "strangle") {
      if (cmp(rat(x.K1), rat(x.K2)) <= 0) eq("strangle_pays_distance", "A strangle pays the distance to its band", "It pays how far the price ends outside the two strikes.", ["put strike at most call strike (true here)"],
        ["Contracts.strangle_equiv"],
        `.pay ${t} (.max (.sub (.const ${lit(x.K1)}) (.obs () ${t}))\n      (.max (.sub (.obs () ${t}) (.const ${lit(x.K2)})) (.const 0)))`,
        `strangle_equiv (by norm_num) ${t}`);
      else refuse("A strangle pays the distance to its band", "The put strike is above the call strike.");
    }
    if (x.o === "boxSpread") {
      const width = sub(rat(x.K2), rat(x.K1));
      claim("box_is_bond", "A box spread is a bond", `It pays ${show(width)} on every path, so it is ${show(width)} zero-coupon bonds.`, [],
        ["Contracts.mk_boxSpread", "Contracts.value_boxSpread"],
        `theorem box_is_bond : product ≈ (zeroCouponBond ${t}).scale (${lit(x.K2)} - ${lit(x.K1)}) :=\n  Contract.Static.mk_eq_mk.1 (mk_boxSpread ${lit(x.K1)} ${lit(x.K2)} ${t})\n\n` +
        `theorem box_value ${MARKET} (Q : Measure Ω) (D : ℝ≥0 → Ω → ℝ)\n    (X : Unit → ℝ≥0 → Ω → ℝ) :\n    product.value Q D X = (${lit(x.K2)} - ${lit(x.K1)}) * (zeroCouponBond ${t} : Contract Unit).value Q D X :=\n  value_boxSpread Q D X ${lit(x.K1)} ${lit(x.K2)} ${t}`);
    }
    if (x.o === "gapCall") {
      eq("gap_eq_digitals", "A gap call is two digitals", "An asset-or-nothing call less the strike in cash-or-nothing calls, both at the trigger.", [],
        ["Contracts.gapCall_equiv_assetOrNothing_sub_digital"],
        `(assetOrNothingCall ${lit(x.K2)} ${t}).both ((digitalCall ${lit(x.K2)} ${t}).scale (-${lit(x.K1)}))`,
        `gapCall_equiv_assetOrNothing_sub_digital ${lit(x.K1)} ${lit(x.K2)} ${t}`);
      if (cmp(rat(x.K1), rat(x.K2)) === 0) eq("gap_at_strike", "Triggered at its strike, it is a call", "The strike and the trigger are equal.", [],
        ["Contracts.gapCall_self_equiv"], `europeanCall ${lit(x.K1)} ${t}`, `gapCall_self_equiv ${lit(x.K1)} ${t}`);
    }
    if (x.o === "cappedCall") {
      if (cmp(rat(x.K1), rat(x.K2)) <= 0) claim("capped_pays", "It pays the call, up to the cap", "Undiscounted, it pays the call amount, but never more than the gap between the strikes.", ["strike at most cap strike (true here)"],
        ["Contracts.cappedCall_payoff_eq"],
        `theorem capped_pays (s : Scenario Unit) :\n    product.pathPV (fun _ ↦ 1) s = min (max (s () ${t} - ${lit(x.K1)}) 0) (${lit(x.K2)} - ${lit(x.K1)}) :=\n  cappedCall_payoff_eq (by norm_num) s`);
      else refuse("It pays the call, up to the cap", "The strike is above the cap strike.");
    }
    if (x.o === "butterfly") claim("butterfly_nonneg", "A butterfly never pays a negative amount", "Its price is therefore never negative, in any market.", ["a discount factor that is not negative"],
      ["Contracts.pathPV_butterfly_nonneg", "Market.price_butterfly_nonneg"],
      `theorem never_negative {D : ℝ≥0 → ℝ} (hD : 0 ≤ D ${t}) (s : Scenario Unit) :\n    0 ≤ product.pathPV D s :=\n  pathPV_butterfly_nonneg hD s ${lit(x.K)} ${lit(x.h)}\n\n` +
      `theorem price_nonneg ${MARKET} (M : Market Unit Ω) (Q : Measure Ω) :\n    0 ≤ M.price Q product :=\n  M.price_butterfly_nonneg Q ${lit(x.K)} ${lit(x.h)} ${t}`);
    if (x.o === "both" && x.a.o === "upAndIn" && x.b.o === "upAndOut" && key(x.a) === key(Object.assign({}, x.b, { o: "upAndIn" })))
      eq("in_plus_out", "Knock-in plus knock-out is the plain payment", "Each path reaches the barrier or does not, so exactly one of the two pays.", [],
        ["Contracts.upAndIn_add_upAndOut_equiv"],
        `.pay ${lit(x.a.T)} ${paren(term(x.a.f))}`,
        `upAndIn_add_upAndOut_equiv ${lit(x.a.B)} ${paren(term(x.a.f))} () ${lit(x.a.T)} ${list(x.a.ts)}`);
    if (x.o === "zeroCouponBond") claim("bond_value", "Its value is the discount factor", "With a fixed discount curve, the bond is worth the discount factor at its date, in every model.", ["a probability measure", "a discount curve that is not random"],
      ["Contracts.value_zeroCouponBond"],
      `theorem bond_value ${MARKET} {Q : Measure Ω} [IsProbabilityMeasure Q]\n    (D : ℝ≥0 → ℝ) (X : Unit → ℝ≥0 → Ω → ℝ) : product.value Q (fun s _ ↦ D s) X = D ${t} :=\n  value_zeroCouponBond D X ${t}`);

    // Black-Scholes closed forms
    const bsFor = { europeanCall: "value_europeanCall", europeanPut: "value_europeanPut", digitalCall: "value_digitalCall",
      assetOrNothingCall: "value_assetOrNothingCall", forward: "value_forward", cappedCall: "value_cappedCall" };
    const strikes = x.o === "cappedCall" ? [x.K1, x.K2] : [x.K];
    if (bsFor[x.o] && cmp(rat(x.T), ZERO) > 0 && strikes.every((k) => cmp(rat(k), ZERO) > 0)) {
      const T = `(${lit(x.T)} : ℝ≥0)`;
      const d = (i, k) => `bsd${i} S_0 ${lit(k)} r σ ${T}`;
      const df = `Real.exp (-r * ${T})`;
      const callF = (k) => `S_0 * Phi (${d(1, k)})\n        - ${lit(k)} * ${df} * Phi (${d(2, k)})`;
      const rhs = {
        europeanCall: () => callF(x.K),
        europeanPut: () => `${lit(x.K)} * ${df} * Phi (-(${d(2, x.K)}))\n        - S_0 * Phi (-(${d(1, x.K)}))`,
        digitalCall: () => `${df} * Phi (${d(2, x.K)})`,
        assetOrNothingCall: () => `S_0 * Phi (${d(1, x.K)})`,
        forward: () => `S_0 - ${lit(x.K)} * ${df}`,
        cappedCall: () => `(${callF(x.K1)})\n      - (${callF(x.K2)})`,
      }[x.o]();
      const hyps = x.o === "cappedCall"
        ? `(h₁ : BSCallHyp Q S_0 ${lit(x.K1)} r σ ${T} Z)\n    (h₂ : BSCallHyp Q S_0 ${lit(x.K2)} r σ ${T} Z)`
        : `(h : BSCallHyp Q S_0 ${lit(x.K)} r σ ${T} Z)`;
      claim("blackScholes", "Black-Scholes price", "In the Black-Scholes model the value is the closed formula in the statement.",
        ["a positive start price and volatility", "a standard normal Z", "a constant interest rate r"],
        ["Contracts.BlackScholes." + bsFor[x.o]],
        `theorem blackScholes ${BS}\n    {S_0 r σ : ℝ} {Z : Ω → ℝ} ${hyps} :\n    product.value Q (fun _ _ ↦ ${df}) (BlackScholes.assets S_0 r σ ${T} Z) =\n      ${rhs} :=\n  BlackScholes.${bsFor[x.o]} ${x.o === "cappedCall" ? "h₁ h₂" : "h"}`);
    } else refuse("A Black-Scholes price", "The page offers the closed formula only for a single call, put, digital, asset-or-nothing call, forward or capped call with positive strikes and date.");

    return { yes, no };
  }
  function isCallPattern(e) {
    if (e.o === "call") return { u: e.u, k: e.k };
    if (e.o === "max" && e.a && e.a.o === "sub" && e.a.b.o === "const" && e.b.o === "const" && rat(e.b.v).n === 0n)
      return { u: e.a.a, k: e.a.b.v };
    return null;
  }
  function isPutPattern(e) {
    if (e.o === "put") return { u: e.u, k: e.k };
    if (e.o === "max" && e.a.o === "sub" && e.a.a.o === "const" && e.b.o === "const" && rat(e.b.v).n === 0n)
      return { u: e.a.b, k: e.a.a.v };
    return null;
  }

  // ------------------------------------------------------------- the file
  const HEADER = "open MeasureTheory MathFinLib MathFinLib.Contracts\nopen scoped NNReal\n\n" +
    "-- one tactic script serves every product, so parts of it are idle on some\n" +
    "set_option linter.unusedTactic false\nset_option linter.unreachableTactic false\n" +
    "set_option linter.unnecessarySeqFocus false\nset_option linter.unusedSimpArgs false\n";
  const body = (product, namespace) => {
    const { yes } = claims(product);
    return `namespace ${namespace}\n\n/-- The product built from blocks. -/\nnoncomputable def product : Contract Unit :=\n${block(term(product))}\n\n` +
      yes.map((c) => c.lean).join("\n\n") + `\n\nend ${namespace}\n`;
  };
  const leanFile = (product) => `import MathFinLib\n\n${HEADER}\n${body(product, "BuiltProduct")}`;

  // ------------------------------------------------------------- proof steps
  /** A key equal for two trees exactly when Lean reads them as the same term. */
  function key(n) {
    if (n === null) return "?";
    if (n.o === "call" || n.o === "put") return key(open(n));
    if (n.o === "zeroCouponBond") return key(open(n));
    const parts = [n.o];
    for (const f of SPEC[n.o].fields) {
      const v = n[f.n];
      if (f.type === "payoff" || f.type === "contract") parts.push(key(v));
      else if (f.type === "dates") parts.push(v.map((t) => show(rat(t))).join(","));
      else if (f.type === "rows") parts.push(v.map((r) => r.map((t) => show(rat(t))).join(":")).join(","));
      else parts.push(show(rat(v)));
    }
    return "(" + parts.join(" ") + ")";
  }
  const same = (a, b) => key(a) === key(b);
  const ins = (o, fields) => Object.assign({ o }, fields);

  /** The linear combination of blocks a contract is, up to reordering. */
  function combination(c, coef = ONE, out = new Map()) {
    if (c.o === "both") { combination(c.a, coef, out); combination(c.b, coef, out); }
    else if (c.o === "scale") combination(c.a, mul(coef, rat(c.c)), out);
    else { const k = key(c); out.set(k, add(out.get(k) || ZERO, coef)); }
    return out;
  }
  const sameCombination = (a, b) => [...new Set([...a.keys(), ...b.keys()])]
    .every((k) => cmp(a.get(k) || ZERO, b.get(k) || ZERO) === 0);
  const cashKeys = (c) => {
    const out = new Map();
    for (const l of legs(raw(c))) {
      const k = show(rat(l.t)) + " " + key(l.e);
      out.set(k, add(out.get(k) || ZERO, l.coef));
    }
    return out;
  };

  const OPENABLE = ["straddle", "strangle", "cappedCall", "boxSpread", "europeanCall", "europeanPut", "forward", "digitalCall"];
  const has = (c, op) => c.o === op || (c.o === "both" && (has(c.a, op) || has(c.b, op))) || (c.o === "scale" && has(c.a, op));
  const openAll = (c, op) => {
    if (c.o === op) return open(c);
    if (c.o === "both") return both(openAll(c.a, op), openAll(c.b, op));
    if (c.o === "scale") return scale(c.c, openAll(c.a, op));
    return c;
  };

  const fail = (why) => ({ ok: false, why });
  const done = (proof) => ({ ok: true, goals: [], proof });
  /** A step that closes a goal by one library theorem: `l ≈ r` must be what it says. */
  const theoremStep = (title, decl, gives, shape) => ({
    title, decls: [decl], gives,
    apply(goal) {
      const s = shape(goal.l);
      if (!s) return fail("The left side is not the shape this theorem speaks about.");
      if (s.why) return fail(s.why);
      if (!same(goal.r, s.r)) return fail("The right side is not what this theorem gives for the left side.");
      return Object.assign(done(() => s.proof), { rhs: s.r });
    },
  });

  const STEPS = {
    refl: {
      title: "Same on both sides", decls: [], gives: "X ≈ X",
      apply: (g) => same(g.l, g.r) ? done(() => "Setoid.refl _") : fail("The two sides are different blocks."),
    },
    symm: {
      title: "Swap the sides", decls: [], gives: "X ≈ Y, from Y ≈ X",
      apply: (g) => ({ ok: true, goals: [{ l: g.r, r: g.l }], proof: (p) => app("Setoid.symm", p[0]) }),
    },
    trans: {
      title: "Go through a middle", decls: [], gives: "X ≈ Z, from X ≈ Y and Y ≈ Z", needsMiddle: true,
      apply: (g, mid) => !mid || holes(mid) ? fail("Fill the middle contract first.")
        : { ok: true, goals: [{ l: g.l, r: mid }, { l: mid, r: g.r }], proof: (p) => app("Setoid.trans", p[0], p[1]) },
    },
    both: {
      title: "Leg by leg", decls: ["Contracts.Contract.both_congr"], gives: "both a b ≈ both c d, from a ≈ c and b ≈ d",
      apply: (g) => g.l.o === "both" && g.r.o === "both"
        ? { ok: true, goals: [{ l: g.l.a, r: g.r.a }, { l: g.l.b, r: g.r.b }], proof: (p) => app("Contract.both_congr", p[0], p[1]) }
        : fail("Both sides must be a “both” block."),
    },
    scale: {
      title: "Under the same number of units", decls: ["Contracts.Contract.scale_congr"], gives: "times r a ≈ times r b, from a ≈ b",
      apply: (g) => g.l.o === "scale" && g.r.o === "scale" && cmp(rat(g.l.c), rat(g.r.c)) === 0
        ? { ok: true, goals: [{ l: g.l.a, r: g.r.a }], proof: (p) => app("Contract.scale_congr", lit(g.l.c), p[0]) }
        : fail("Both sides must be a “times” block with the same number."),
    },
    algebra: {
      title: "Reorder, collect and cancel legs", decls: ["Contracts.Contract.Static.mk_eq_mk"], gives: "two sides holding the same units of the same blocks",
      apply: (g) => !same(g.l, g.r) && sameCombination(combination(g.l), combination(g.r))
        ? done(() => ({ tactic: ["exact Contract.Static.mk_eq_mk.1 (by",
          "  simp only [Contract.Static.mk_both, Contract.Static.mk_scale] <;> module)"] }))
        : fail(same(g.l, g.r) ? "The sides are already the same: use “Same on both sides”."
          : "The two sides do not hold the same units of the same blocks."),
    },
    cash: {
      title: "Add up the payments", decls: ["Contracts.Contract.pathPV_both", "Contracts.Contract.pathPV_scale"], gives: "two sides paying the same amounts on the same dates",
      apply: (g) => {
        if (!sameCombination(cashKeys(g.l), cashKeys(g.r)))
          return fail("The two sides do not pay the same amounts on the same dates.");
        if (usesOp(g.l, ["mean", "geomAsianCall", "arithAsianCall", "averageStrikeCall", "fixedFlows"]) ||
            usesOp(g.r, ["mean", "geomAsianCall", "arithAsianCall", "averageStrikeCall", "fixedFlows"]))
          return fail("This step does not work with averages or coupon schedules.");
        if (same(g.l, g.r)) return fail("The sides are already the same: use “Same on both sides”.");
        const defs = [...new Set([...defsOf(g.l), ...defsOf(g.r), "Payoff.eval"])];
        return done(() => ({ fun: "D s", tactic: [asWritten(defs, 0) + finish("")] }));
      },
    },
    cases: {
      title: "Compare the payoffs case by case", decls: [], gives: "two one-date amounts built from straight lines that agree at every price",
      apply: (g) => {
        const a = oneDate(g.l), b = oneDate(g.r);
        if (!a.ok || !b.ok) return fail("Each side must pay and look at one date only.");
        if (cmp(rat(a.T), rat(b.T)) !== 0) return fail("The two sides pay on different dates.");
        const unfoldable = ["mean", "geomAsianCall", "arithAsianCall", "averageStrikeCall", "fixedFlows"];
        if (usesOp(g.l, unfoldable) || usesOp(g.r, unfoldable))
          return fail("This step does not work with averages or coupon schedules.");
        const why = linearity(a.amount, a.T) || linearity(b.amount, b.T);
        if (why) return fail("This step needs payoffs made of straight lines: " + why + ".");
        const at = difference(pl(a.amount), pl(b.amount));
        if (at !== null) return fail(`The two sides differ when the price is ${show(at)}.`);
        const corners = (a.amount && countCases(a.amount)) + countCases(b.amount);
        if (corners > 7) return fail("Too many “larger of” and “smaller of” blocks to split into cases.");
        if (same(g.l, g.r)) return fail("The sides are already the same: use “Same on both sides”.");
        const defs = [...new Set([...defsOf(g.l), ...defsOf(g.r), "Payoff.eval"])];
        const side = (one) => one.legs.map((l) => cmp(l.coef, ONE) === 0 ? expr(l.e, 1) : `${lit(l.coef)} * ${expr(l.e, 2)}`);
        const splits = corners ? "simp only [max_def, min_def]; split_ifs <;> linarith" : "ring";
        return done(() => ({ fun: "D s", tactic: [
          // the type is written out: two sides made of numerals only would be read in `Float`
          "have e :\n    (" + wrapSum(side(a), 4).slice(4) + " : ℝ) =\n" + wrapSum(side(b), 4) + " := by",
          "  " + splits,
          wrapList("simp only ", defs, 0),
          `linear_combination D ${lit(a.T)} * e`] }));
      },
    },
    open: {
      title: "Open the blocks", decls: [], gives: "replaces a ready-made block by its definition, on both sides", needsChoice: OPENABLE,
      apply: (g, _m, choice) => {
        if (!OPENABLE.includes(choice)) return fail("Choose which block to open.");
        if (!has(g.l, choice) && !has(g.r, choice)) return fail(`Neither side holds a “${SPEC[choice].title}” block.`);
        return { ok: true, goals: [{ l: openAll(g.l, choice), r: openAll(g.r, choice) }], proof: (p) => p[0] };
      },
    },
    parity: theoremStep("Put-call parity", "Contracts.mk_europeanCall", "call ≈ put + forward, same strike and date",
      (l) => l.o === "europeanCall" && { r: both(ins("europeanPut", { K: l.K, T: l.T }), ins("forward", { K: l.K, T: l.T })),
        proof: app("Contract.Static.mk_eq_mk.1", app("mk_europeanCall", lit(l.K), lit(l.T))) }),
    parityOn: theoremStep("Parity on any amount", "Contracts.Contract.pay_call_equiv", "pay (call on u) ≈ pay (put on u) + pay (u − K)",
      (l) => {
        const c = l.o === "pay" && isCallPattern(l.e);
        return c && { r: both(pay(l.t, { o: "put", u: c.u, k: c.k }), pay(l.t, bin("sub", c.u, K(c.k)))),
          proof: app("Contract.pay_call_equiv", lit(l.t), term(c.u), lit(c.k)) };
      }),
    straddle: theoremStep("Straddle pays the distance", "Contracts.straddle_equiv", "straddle ≈ pay max(S − K, K − S)",
      (l) => l.o === "straddle" && { r: pay(l.T, bin("max", bin("sub", S(l.T), K(l.K)), bin("sub", K(l.K), S(l.T)))),
        proof: app("straddle_equiv", lit(l.K), lit(l.T)) }),
    strangle: theoremStep("Strangle pays the distance", "Contracts.strangle_equiv", "strangle ≈ pay the distance to the band",
      (l) => l.o === "strangle" && (cmp(rat(l.K1), rat(l.K2)) > 0 ? { why: "The put strike is above the call strike." }
        : { r: pay(l.T, bin("max", bin("sub", K(l.K1), S(l.T)), bin("max", bin("sub", S(l.T), K(l.K2)), K("0")))),
          proof: "strangle_equiv (by norm_num) " + lit(l.T) })),
    box: theoremStep("A box is a bond", "Contracts.mk_boxSpread", "box spread ≈ (K₂ − K₁) bonds",
      (l) => {
        if (l.o !== "boxSpread") return null;
        const w = show(sub(rat(l.K2), rat(l.K1)));
        return { r: scale(w, ins("zeroCouponBond", { T: l.T })),
          proof: { tactic: ["refine Contract.Static.mk_eq_mk.1 ?_",
            `simpa only [Contract.Static.mk_scale, show (${lit(l.K2)} : ℝ) - ${lit(l.K1)} = ${lit(w)} by norm_num]`,
            `  using mk_boxSpread ${lit(l.K1)} ${lit(l.K2)} ${lit(l.T)}`] } };
      }),
    gap: theoremStep("Gap call as digitals", "Contracts.gapCall_equiv_assetOrNothing_sub_digital", "gap call ≈ asset-or-nothing − K₁ digitals",
      (l) => l.o === "gapCall" && (cmp(rat(l.K1), ZERO) <= 0 ? { why: "The page writes this step for a positive strike only." }
        : { r: both(ins("assetOrNothingCall", { K: l.K2, T: l.T }), scale(show(neg(rat(l.K1))), ins("digitalCall", { K: l.K2, T: l.T }))),
          proof: app("gapCall_equiv_assetOrNothing_sub_digital", lit(l.K1), lit(l.K2), lit(l.T)) })),
    callDigitals: theoremStep("Call as digitals", "Contracts.europeanCall_equiv_assetOrNothing_sub_digital", "call ≈ asset-or-nothing − K digitals",
      (l) => l.o === "europeanCall" && (cmp(rat(l.K), ZERO) <= 0 ? { why: "The page writes this step for a positive strike only." }
        : { r: both(ins("assetOrNothingCall", { K: l.K, T: l.T }), scale(show(neg(rat(l.K))), ins("digitalCall", { K: l.K, T: l.T }))),
          proof: app("europeanCall_equiv_assetOrNothing_sub_digital", lit(l.K), lit(l.T)) })),
    knock: theoremStep("Knock-in plus knock-out", "Contracts.upAndIn_add_upAndOut_equiv", "up-and-in + up-and-out ≈ the plain payment",
      (l) => l.o === "both" && l.a.o === "upAndIn" && l.b.o === "upAndOut" && same(l.a, Object.assign({}, l.b, { o: "upAndIn" })) &&
        { r: pay(l.a.T, l.a.f), proof: app("upAndIn_add_upAndOut_equiv", lit(l.a.B), term(l.a.f), "()", lit(l.a.T), list(l.a.ts)) }),
  };
  function countCases(e) {
    return (e.o === "max" || e.o === "min" ? 1 : 0) +
      (e.a ? countCases(e.a) : 0) + (e.b ? countCases(e.b) : 0);
  }

  /** Walk a proof tree against its goal. A node: {s: step, kids: [], mid?, choice?} or null. */
  function check(goal, node) {
    if (!node) return { goal, node, open: 1 };
    const step = STEPS[node.s];
    const res = step.apply(goal, node.mid, node.choice);
    if (!res.ok) return { goal, node, error: res.why, open: 1 };
    const kids = res.goals.map((g, i) => check(g, node.kids[i] || null));
    return { goal, node, res, kids, open: kids.reduce((s, k) => s + k.open, 0) };
  }

  const stmt = (g, indent) => `${block(term(g.l), indent)} ≈\n${block(term(g.r), indent + 2)}`;
  const contractType = (g, indent) => " ".repeat(indent) + `(${layout(term(g.l), indent + 1)} : Contract Unit) ≈\n` + block(term(g.r), indent + 2);
  /** The proof as Lean tactic lines: every step states its goal, so each is elaborated alone. */
  function proofText(tree, indent) {
    if (tree.node.s === "open") {
      const inner = tree.kids[0];
      return [`${" ".repeat(indent)}show`, contractType(inner.goal, indent + 4),
        `${" ".repeat(indent + 2)}from by`, ...proofText(inner, indent + 4)];
    }
    const pad = " ".repeat(indent);
    const p = tree.res.proof(tree.kids.map((k, i) => `h${i + 1}`));
    const lines = [];
    tree.kids.forEach((k, i) => {
      lines.push(`${pad}have h${i + 1} :`);
      lines.push(contractType(k.goal, indent + 4) + " := by");
      lines.push(...proofText(k, indent + 2));
    });
    if (typeof p === "object" && p.tactic) {
      if (p.fun) lines.push(`${pad}intro ${p.fun}`);
      for (const t of p.tactic) lines.push(...t.split("\n").map((l) => pad + l));
    } else lines.push(`${pad}exact ${layout(p, indent + 6)}`);
    return lines;
  }
  const proofBody = (goal, tree, namespace) => {
    const t = check(goal, tree);
    if (t.open) throw new Error("the proof has open slots");
    const lines = proofText(t, 2);
    // `show … from` is a term, so it is handed to `exact`
    const fixed = lines.join("\n").replace(/^(\s*)show$/gm, "$1exact show");
    return fold(`namespace ${namespace}\n\ntheorem goal :\n${contractType(goal, 4)} := by\n${fixed}\n\nend ${namespace}\n`);
  };
  const proofFile = (goal, tree) => `import MathFinLib\n\n${HEADER}\n${proofBody(goal, tree, "BuiltProof")}`;

  // ------------------------------------------------------------- examples and puzzles
  const c = (o, fields) => Object.assign(fresh(o), fields);
  const num_ = (v) => ({ o: "const", v });
  const floorCap = (floor, cap, T) => pay(T, bin("max", num_(floor), bin("min", S(T), num_(cap))));
  const EXAMPLES = [
    { id: "note", title: "Floored and capped index note", product: floorCap("90", "130", "1") },
    { id: "call", title: "European call", product: c("europeanCall", {}) },
    { id: "put", title: "European put", product: c("europeanPut", {}) },
    { id: "forward", title: "Forward", product: c("forward", {}) },
    { id: "straddle", title: "Straddle", product: c("straddle", {}) },
    { id: "strangle", title: "Strangle", product: c("strangle", {}) },
    { id: "butterfly", title: "Butterfly", product: c("butterfly", {}) },
    { id: "capped", title: "Capped call", product: c("cappedCall", { K1: "100", K2: "120" }) },
    { id: "box", title: "Box spread", product: c("boxSpread", {}) },
    { id: "digital", title: "Digital call", product: c("digitalCall", {}) },
    { id: "gap", title: "Gap call", product: c("gapCall", { K1: "90", K2: "100" }) },
    { id: "asset", title: "Asset-or-nothing call", product: c("assetOrNothingCall", {}) },
    { id: "bond", title: "Fixed coupon bond", product: c("fixedFlows", {}) },
    { id: "zero", title: "Zero-coupon bond", product: c("zeroCouponBond", {}) },
    { id: "asian", title: "Asian call", product: c("arithAsianCall", {}) },
    { id: "avgstrike", title: "Average-strike call", product: c("averageStrikeCall", { ts: ["0.5", "1"] }) },
    { id: "geo", title: "Geometric Asian call", product: c("geomAsianCall", { ts: ["0.5", "1"] }) },
    { id: "upin", title: "Up-and-in call", product: c("upAndIn", { f: { o: "call", u: S("1"), k: "100" } }) },
    { id: "upout", title: "Up-and-out call", product: c("upAndOut", { f: { o: "call", u: S("1"), k: "100" } }) },
    { id: "fwdstart", title: "Forward-start call", product: c("forwardStartCall", {}) },
    { id: "inout", title: "Knock-in plus knock-out", product: both(c("upAndIn", { f: S("1") }), c("upAndOut", { f: S("1") })) },
    { id: "power", title: "Squared-price call", product: pay("1", { o: "call", u: { o: "pow", a: S("1"), p: "2" }, k: "10000" }) },
    { id: "callOn", title: "Call written as blocks", product: pay("1", { o: "call", u: S("1"), k: "100" }) },
  ];
  const callC = (k) => c("europeanCall", { K: k }), putC = (k) => c("europeanPut", { K: k });
  const fwd = c("forward", {}), bond = c("zeroCouponBond", {}), node = (s, kids = [], extra) => Object.assign({ s, kids }, extra);
  const PUZZLES = [
    { id: "parity", title: "Put-call parity by parts",
      say: "A call is a put plus a forward. Open the three blocks, then use parity on the price itself.",
      goal: { l: callC("100"), r: both(putC("100"), fwd) },
      solution: node("open", [node("open", [node("open", [node("parityOn")], { choice: "forward" })], { choice: "europeanPut" })], { choice: "europeanCall" }) },
    { id: "forward", title: "A forward is a call less a put",
      say: "Go through the middle “put and forward, less the put”, then use parity on one leg.",
      goal: { l: fwd, r: both(callC("100"), scale("-1", putC("100"))) },
      middle: both(both(putC("100"), fwd), scale("-1", putC("100"))),
      solution: node("trans", [node("algebra"), node("both", [node("symm", [node("parity")]), node("refl")])],
        { mid: both(both(putC("100"), fwd), scale("-1", putC("100"))) }) },
    { id: "box", title: "A box is a bond",
      say: "The four options of a box spread are worth twenty bonds. Go through the box spread block.",
      goal: { l: both(c("cappedCall", { K1: "90", K2: "110" }), both(putC("110"), scale("-1", putC("90")))), r: scale("20", bond) },
      middle: c("boxSpread", {}),
      solution: node("trans", [node("open", [node("refl")], { choice: "boxSpread" }), node("box")], { mid: c("boxSpread", {}) }) },
    { id: "straddle", title: "A straddle is a call plus a put",
      say: "The call and the put together pay the distance from the price to the strike.",
      goal: { l: both(callC("100"), putC("100")), r: pay("1", bin("max", bin("sub", S("1"), num_("100")), bin("sub", num_("100"), S("1")))) },
      middle: c("straddle", {}),
      solution: node("trans", [node("open", [node("refl")], { choice: "straddle" }), node("straddle")], { mid: c("straddle", {}) }) },
    { id: "note", title: "A floored and capped note is bonds and a call spread",
      say: "The note pays the price, but at least 90 and at most 130. Show it is 90 bonds and a capped call.",
      goal: { l: floorCap("90", "130", "1"), r: both(scale("90", bond), c("cappedCall", { K1: "90", K2: "130" })) },
      solution: node("cases") },
  ];

  // A step that closes a puzzle alone, when the puzzle is meant to be solved another way.
  const uses = (n, s) => !!n && (n.s === s || (n.kids || []).some((k) => uses(k, s)));
  const shortcuts = (p) => Object.keys(STEPS).filter((s) =>
    !uses(p.solution, s) && check(p.goal, { s, kids: [] }).open === 0);

  const api = { Q, rat, add, sub, mul, div, cmp, show, lit, num, isNum, isDate, SPEC, LIMITS, fresh, fieldOk, validate, holes, size,
    open, raw, legs, oneDate, linearity, evalF, evalQ, cashflows, compile, normalize, hedge, hEval, pl, plAt, difference,
    term, flat, claims, body, leanFile, key, same, STEPS, OPENABLE, check, proofBody, proofFile, EXAMPLES, PUZZLES, shortcuts, HEADER, obsDates };
  if (typeof module !== "undefined" && module.exports) module.exports = api;
  else root.MFBuilder = api;
})(typeof self !== "undefined" ? self : this);
