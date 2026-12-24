// Writes MathFinLibTest/Builder.lean from the builder's own code (node tests/fixtures/builder_gen.js).
"use strict";
const path = require("path");
const B = require(path.join(__dirname, "../../tools/verify/site_assets/builder-core.js"));

const c = (o, fields) => Object.assign(B.fresh(o), fields);
const K = (v) => ({ o: "const", v });
const S = (t) => ({ o: "obs", t });
const bin = (o, a, b) => ({ o, a, b });
const pay = (t, e) => ({ o: "pay", t, e });
const both = (a, b) => ({ o: "both", a, b });
const scale = (k, a) => ({ o: "scale", c: k, a });
const call = (k, T = "1") => c("europeanCall", { K: k, T });
const put = (k, T = "1") => c("europeanPut", { K: k, T });

// Products beyond the page's examples: shapes a visitor may build.
const EXTRA = [
  { id: "ratio", product: both(call("90"), scale("-2", call("110"))) },
  { id: "collar", product: both(pay("1", S("1")), both(put("80"), scale("-1", call("120")))) },
  { id: "seagull", product: both(scale("-1", put("80")), both(call("100"), scale("-1", call("120")))) },
  { id: "fractions", product: pay("0.5", bin("max", bin("mul", K("1/3"), S("0.5")), bin("sub", S("0.5"), K("12.5")))) },
  { id: "negative", product: pay("2", bin("min", bin("sub", K("-5"), S("2")), K("-7.25"))) },
  { id: "nested", product: pay("1", bin("max", bin("min", S("1"), K("130")), bin("max", bin("sub", S("1"), K("40")), K("90")))) },
  { id: "tent", product: pay("1", bin("max", K("0"), bin("sub", K("20"), bin("max", bin("sub", S("1"), K("100")), bin("sub", K("100"), S("1")))))) },
  { id: "twodates", product: both(c("zeroCouponBond", { T: "0.5" }), call("100", "2")) },
  { id: "product2", product: pay("1", bin("mul", S("1"), S("1"))) },
  { id: "chooserlike", product: both(call("100", "2"), scale("0.5", put("95", "1"))) },
  { id: "scaledNote", product: scale("10", pay("1", bin("max", K("90"), bin("min", S("1"), K("130"))))) },
];

const step = (s, kids = [], extra) => Object.assign({ s, kids }, extra);
// Proof steps the puzzles do not reach.
const PROOFS = [
  { id: "cash", goal: { l: both(call("100"), call("100")), r: scale("2", pay("1", { o: "call", u: S("1"), k: "100" })) }, tree: step("cash") },
  { id: "strangle", goal: { l: c("strangle", {}), r: null }, tree: step("strangle") },
  { id: "gap", goal: { l: c("gapCall", { K1: "90", K2: "100" }), r: null }, tree: step("gap") },
  { id: "digitals", goal: { l: call("100"), r: null }, tree: step("callDigitals") },
  { id: "knock", goal: { l: both(c("upAndIn", { f: S("1") }), c("upAndOut", { f: S("1") })), r: null }, tree: step("knock") },
  { id: "scaled", goal: { l: scale("3", c("straddle", {})), r: null }, tree: step("scale", [step("straddle")]) },
  { id: "boxNegative", goal: { l: c("boxSpread", { K1: "110", K2: "90" }), r: null }, tree: step("box") },
  { id: "cancel", goal: { l: both(both(call("100"), put("100")), scale("-1", call("100"))), r: put("100") }, tree: step("algebra") },
  { id: "openCapped", goal: { l: c("cappedCall", {}), r: both(call("90"), scale("-1", call("110"))) }, tree: step("open", [step("refl")], { choice: "cappedCall" }) },
  { id: "openOthers", goal: { l: both(c("forward", {}), c("digitalCall", {})), r: both(pay("1", bin("sub", S("1"), K("100"))), pay("1", bin("lt", K("100"), S("1")))) },
    tree: step("open", [step("open", [step("refl")], { choice: "digitalCall" })], { choice: "forward" }) },
  { id: "casesLegs", goal: { l: c("straddle", {}), r: pay("1", bin("max", bin("sub", S("1"), K("100")), bin("sub", K("100"), S("1")))) }, tree: step("cases") },
];

// A theorem step fixes its right side.
function rhs(p) {
  const goal = { l: p.goal.l, r: p.goal.r };
  if (goal.r) return goal;
  const inner = p.tree.s === "scale" ? { l: goal.l.a, r: null } : goal;
  const res = B.STEPS[p.tree.s === "scale" ? p.tree.kids[0].s : p.tree.s].apply({ l: inner.l, r: { o: "zeroCouponBond", T: "1" } });
  if (res.ok) throw new Error("unexpected");
  // ask the step what it gives by trying its own shapes
  const l = inner.l;
  const gives = {
    strangle: () => pay(l.T, bin("max", bin("sub", K(l.K1), S(l.T)), bin("max", bin("sub", S(l.T), K(l.K2)), K("0")))),
    gap: () => both(c("assetOrNothingCall", { K: l.K2, T: l.T }), scale("-" + l.K1, c("digitalCall", { K: l.K2, T: l.T }))),
    callDigitals: () => both(c("assetOrNothingCall", { K: l.K, T: l.T }), scale("-" + l.K, c("digitalCall", { K: l.K, T: l.T }))),
    knock: () => pay(l.a.T, l.a.f),
    straddle: () => pay(l.T, bin("max", bin("sub", S(l.T), K(l.K)), bin("sub", K(l.K), S(l.T)))),
    box: () => scale(B.show(B.sub(B.rat(l.K2), B.rat(l.K1))), c("zeroCouponBond", { T: l.T })),
  }[p.tree.s === "scale" ? p.tree.kids[0].s : p.tree.s]();
  return { l: goal.l, r: p.tree.s === "scale" ? scale(goal.l.c, gives) : gives };
}

const camel = (id) => id[0].toUpperCase() + id.slice(1);
const products = B.EXAMPLES.concat(EXTRA);
const proofs = B.PUZZLES.map((p) => ({ id: "puzzle" + camel(p.id), goal: p.goal, tree: p.solution }))
  .concat(PROOFS.map((p) => ({ id: "step" + camel(p.id), goal: rhs(p), tree: p.tree })));

function leanTestFile() {
  const head = `/-
Copyright (c) 2026 Raphael Coelho. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Raphael Coelho
-/
module

public import MathFinLib

/-!
# What the contract builder writes

The website's builder (\`tools/verify/site_assets/builder-core.js\`) turns a tree of blocks into a
Lean file. This module holds its output for ${products.length} products and ${proofs.length} block proofs, so that every
build compiles what the page generates.

Generated by \`node tests/fixtures/builder_gen.js\`; \`tests/test_site_builder.py\` compares it byte
for byte. Do not edit by hand.
-/

@[expose] public section

set_option linter.style.longFile 0

${B.HEADER}`;
  return head +
    products.map((p) => "\n" + B.body(p.product, "BuilderTest." + camel(p.id))).join("") +
    proofs.map((p) => "\n" + B.proofBody(p.goal, p.tree, "BuilderTest." + camel(p.id))).join("");
}

module.exports = { products, proofs, leanTestFile };
if (require.main === module)
  require("fs").writeFileSync(path.join(__dirname, "../../MathFinLibTest/Builder.lean"), leanTestFile());
