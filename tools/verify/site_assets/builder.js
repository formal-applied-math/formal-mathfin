// The builder page (build.html): blocks you can pick up and drop, the term sheet, the payoff
// picture, the hedge, the theorems that apply, the Lean file and the block proofs. The model is in
// builder-core.js. Nothing here writes HTML from data: every node is made with createElement.
(() => {
  "use strict";
  const B = window.MFBuilder;
  const rootEl = document.getElementById("mfb");
  if (!B || !rootEl) return;
  const urls = JSON.parse(document.getElementById("mfb-decls").textContent);
  const base = document.body.dataset.base || "";

  // ---------------------------------------------------------------- DOM helpers
  const el = (tag, attrs, ...kids) => {
    const ns = ["svg", "path", "line", "circle", "text", "g", "rect"].includes(tag);
    const e = ns ? document.createElementNS("http://www.w3.org/2000/svg", tag) : document.createElement(tag);
    for (const [k, v] of Object.entries(attrs || {})) {
      if (v === null || v === undefined || v === false) continue;
      if (k.startsWith("on")) e.addEventListener(k.slice(2), v);
      else e.setAttribute(k, v === true ? "" : v);
    }
    for (const k of kids.flat()) if (k !== null && k !== undefined && k !== false) e.append(k);
    return e;
  };
  const clone = (x) => JSON.parse(JSON.stringify(x));
  const fmt = (x) => (Math.round(x * 1e4) / 1e4).toString().replace("-", "−");
  const shown = (s) => B.show(B.rat(s)).replace("-", "−");

  // ---------------------------------------------------------------- state
  const fromPuzzle = (p) => ({ puzzle: p.id, l: clone(p.goal.l), r: clone(p.goal.r), tree: null });
  let state = { tab: "product", product: clone(B.EXAMPLES[0].product), proof: fromPuzzle(B.PUZZLES[0]) };
  const past = [], future = [];
  let held = null;      // {kind: "new"|"move"|"step", ...}
  let message = "";

  const commit = (change) => {
    const before = JSON.stringify(state);
    change();
    if (JSON.stringify(state) === before) return;
    past.push(before);
    if (past.length > 200) past.shift();
    future.length = 0;
    writeHash();
  };
  const travel = (from, to) => {
    if (!from.length) return;
    to.push(JSON.stringify(state));
    state = JSON.parse(from.pop());
    held = null;
    writeHash();
    render();
  };

  // ---------------------------------------------------------------- the link
  const b64 = (s) => btoa(String.fromCharCode(...new TextEncoder().encode(s))).replace(/\+/g, "-").replace(/\//g, "_").replace(/=+$/, "");
  const unb64 = (s) => new TextDecoder("utf-8", { fatal: true }).decode(
    Uint8Array.from(atob(s.replace(/-/g, "+").replace(/_/g, "/")), (c) => c.charCodeAt(0)));
  function writeHash() {
    const data = state.tab === "product" ? { p: state.product }
      : { q: { puzzle: state.proof.puzzle, l: state.proof.l, r: state.proof.r, tree: state.proof.tree } };
    history.replaceState(null, "", "#v1." + b64(JSON.stringify(data)));
  }
  const validTree = (n, depth = 0, count = { n: 0 }) => {
    if (n === null || n === undefined) return null;
    if (depth > 8 || ++count.n > 24 || typeof n !== "object") throw new Error("proof too large");
    if (!Object.prototype.hasOwnProperty.call(B.STEPS, n.s)) throw new Error("unknown step");
    const out = { s: n.s, kids: [] };
    if (n.mid !== undefined && n.mid !== null) out.mid = B.validate(n.mid, "contract");
    if (n.choice !== undefined) { if (!B.OPENABLE.includes(n.choice)) throw new Error("unknown block"); out.choice = n.choice; }
    if (n.kids !== undefined) {
      if (!Array.isArray(n.kids) || n.kids.length > 2) throw new Error("bad proof");
      out.kids = n.kids.map((k) => validTree(k, depth + 1, count));
    }
    return out;
  };
  function readHash() {
    const h = location.hash;
    if (!h) return;
    try {
      if (!h.startsWith("#v1.") || h.length > 12000) throw new Error("not a version 1 link");
      const data = JSON.parse(unb64(h.slice(4)));
      if (data && data.q) {
        const q = data.q;
        const known = B.PUZZLES.find((p) => p.id === q.puzzle);
        const proof = known ? fromPuzzle(known)
          : { puzzle: "own", l: B.validate(q.l ?? null, "contract"), r: B.validate(q.r ?? null, "contract"), tree: null };
        proof.tree = validTree(q.tree);
        state.proof = proof;
        state.tab = "proof";
      } else if (data && "p" in data) {
        state.product = B.validate(data.p, "contract");
        state.tab = "product";
      } else throw new Error("empty link");
    } catch (e) {
      message = "This link could not be read, so the page shows an example instead.";
    }
  }

  // ---------------------------------------------------------------- locations in the trees
  // A location: {root: "product"|"l"|"r"|"mid:<kid path>", path: [field, …]}
  const proofNode = (kidPath) => kidPath.reduce((n, i) => n && n.kids[i], state.proof.tree);
  const rootOf = (root) => {
    if (root === "product") return { get: () => state.product, set: (v) => { state.product = v; } };
    if (root === "l" || root === "r") return { get: () => state.proof[root], set: (v) => { state.proof[root] = v; state.proof.tree = state.proof.tree && clone(state.proof.tree); } };
    const node = proofNode(root.slice(4).split(".").filter(Boolean).map(Number));
    return { get: () => node.mid ?? null, set: (v) => { node.mid = v; node.kids = []; } };
  };
  const getAt = (loc) => loc.path.reduce((n, f) => n[f], rootOf(loc.root).get());
  const setAt = (loc, value) => {
    const r = rootOf(loc.root);
    if (!loc.path.length) return r.set(value);
    const parent = loc.path.slice(0, -1).reduce((n, f) => n[f], r.get());
    parent[loc.path[loc.path.length - 1]] = value;
  };
  const sameLoc = (a, b) => a.root === b.root && a.path.join(".") === b.path.join(".");
  const inside = (outer, loc) => outer.root === loc.root && outer.path.length < loc.path.length &&
    outer.path.every((f, i) => loc.path[i] === f);
  const sortOf = (h) => h.kind === "new" ? B.SPEC[h.op].sort : h.kind === "move" ? h.sort : "step";

  // ---------------------------------------------------------------- moving blocks
  const firstHole = (node, sort) => B.SPEC[node.o].fields.find((f) => f.type === sort && node[f.n] === null);
  function drop(h, target) {
    message = "";
    if (target.kind === "trash") {
      if (h.kind === "move") commit(() => setAt(h.loc, null));
      return;
    }
    if (target.kind === "proof") {
      if (h.kind !== "step") return;
      return placeStep(h.s, target.kids);
    }
    if (h.kind === "step" || sortOf(h) !== target.sort) {
      message = h.kind === "step" ? "A proof step goes in a proof slot." : `This slot takes ${target.sort === "payoff" ? "an amount" : "a contract"}.`;
      return;
    }
    const loc = target.loc;
    if (h.kind === "move" && (sameLoc(h.loc, loc) || inside(h.loc, loc))) return;
    commit(() => {
      let node;
      if (h.kind === "new") node = B.fresh(h.op);
      else { node = clone(getAt(h.loc)); setAt(h.loc, null); }
      const old = getAt(loc);
      // dropping onto a block: the new block takes it in, if it has room
      if (old) { const f = firstHole(node, target.sort); if (f) node[f.n] = old; }
      setAt(loc, node);
      if (B.size(rootOf(loc.root).get()) > B.LIMITS.nodes) { setAt(loc, old); message = "That is more blocks than the builder keeps."; }
    });
  }
  function placeStep(s, kids) {
    const whole = B.check({ l: state.proof.l, r: state.proof.r }, state.proof.tree);
    const at = kids.reduce((t, i) => t.kids[i], whole);
    if (B.holes(state.proof.l) || B.holes(state.proof.r)) { message = "Fill both sides of the goal first."; return; }
    const step = B.STEPS[s];
    const node = { s, kids: [] };
    if (!step.needsMiddle && !step.needsChoice) {
      const res = step.apply(at.goal);
      if (!res.ok) { message = `“${step.title}” does not fit here. ${res.why}`; return; }
    }
    if (step.needsChoice) {
      const choice = step.needsChoice.find((op) => step.apply(at.goal, null, op).ok);
      if (!choice) { message = "There is no ready-made block to open here."; return; }
      node.choice = choice;
    }
    commit(() => {
      if (!kids.length) state.proof.tree = node;
      else proofNode(kids.slice(0, -1)).kids[kids[kids.length - 1]] = node;
    });
  }
  function removeStep(kids) {
    commit(() => {
      if (!kids.length) state.proof.tree = null;
      else proofNode(kids.slice(0, -1)).kids[kids[kids.length - 1]] = null;
    });
  }

  // ---------------------------------------------------------------- pick up, drag, keyboard
  const targets = new WeakMap();
  const fits = (h, t) => t.kind === "trash" ? h.kind === "move" : t.kind === "proof" ? h.kind === "step"
    : h.kind !== "step" && sortOf(h) === t.sort && !(h.kind === "move" && (sameLoc(h.loc, t.loc) || inside(h.loc, t.loc)));
  const markTargets = (h) => {
    for (const e of rootEl.querySelectorAll("[data-target]")) e.classList.toggle("can", !!h && fits(h, targets.get(e)));
    rootEl.classList.toggle("holding", !!h);
    const bar = document.getElementById("mfb-hand");
    if (bar) {
      bar.hidden = !h;
      if (h) bar.firstChild.textContent = `Holding “${h.label}”. Choose a marked place, or press Escape.`;
    }
  };
  const pickUp = (h) => {
    held = h; markTargets(h);
    const first = rootEl.querySelector("[data-target].can.empty") || rootEl.querySelector("[data-target].can");
    return first;
  };
  const release = () => { held = null; markTargets(null); };
  const finish = (h, t, refocus) => {
    held = null;
    drop(h, t);
    render(refocus);
  };

  let drag = null, swallow = false;
  function dragStart(ev, h) {
    if (ev.button !== 0) return;
    drag = { h, x: ev.clientX, y: ev.clientY, ghost: null, id: ev.pointerId };
  }
  addEventListener("pointermove", (ev) => {
    if (!drag || ev.pointerId !== drag.id) return;
    if (!drag.ghost) {
      if (Math.hypot(ev.clientX - drag.x, ev.clientY - drag.y) < 6) return;
      drag.ghost = el("div", { class: "ghost " + (drag.h.kind === "step" ? "step" : sortOf(drag.h)) }, drag.h.label);
      document.body.append(drag.ghost);
      held = null;
      markTargets(drag.h);
    }
    drag.ghost.style.transform = `translate(${ev.clientX + 8}px, ${ev.clientY + 8}px)`;
    const over = targetAt(ev);
    for (const e of rootEl.querySelectorAll(".over")) e.classList.remove("over");
    if (over) over.classList.add("over");
    if (ev.clientY < 70) scrollBy(0, -14);
    else if (ev.clientY > innerHeight - 50) scrollBy(0, 14);
    ev.preventDefault();
  }, { passive: false });
  const targetAt = (ev) => {
    let e = document.elementFromPoint(ev.clientX, ev.clientY);
    // the innermost place decides: a block aimed at a slot inside does not fall through to the
    // block around it and replace that
    while (e && e !== rootEl && !(e.dataset && e.dataset.target !== undefined)) e = e.parentElement;
    return e && e !== rootEl && fits(drag.h, targets.get(e)) ? e : null;
  };
  const dragEnd = (ev, cancelled) => {
    if (!drag || ev.pointerId !== drag.id) return;
    const d = drag;
    if (d.ghost) {
      const over = cancelled ? null : targetAt(ev);
      d.ghost.remove();
      drag = null;
      swallow = true;
      setTimeout(() => { swallow = false; }, 0);
      if (over) finish(d.h, targets.get(over)); else release();
    } else drag = null;
  };
  addEventListener("pointerup", (ev) => dragEnd(ev, false));
  addEventListener("pointercancel", (ev) => dragEnd(ev, true));
  // A click while holding drops on the place clicked.
  rootEl.addEventListener("click", (ev) => {
    if (swallow) { ev.stopPropagation(); ev.preventDefault(); return; }
    if (!held) return;
    let e = ev.target;
    while (e && e !== rootEl) {
      if (e.dataset.target !== undefined) {
        ev.stopPropagation(); ev.preventDefault();
        if (fits(held, targets.get(e))) finish(held, targets.get(e), e.dataset.key);
        return;
      }
      if (e.matches("input, select, .x, .opn, a, [data-pick]")) return;
      e = e.parentElement;
    }
  }, true);
  addEventListener("keydown", (ev) => {
    const typing = ev.target.matches && ev.target.matches("input, textarea, select");
    if ((ev.ctrlKey || ev.metaKey) && !typing && ev.key.toLowerCase() === "z") {
      ev.preventDefault();
      ev.shiftKey ? travel(future, past) : travel(past, future);
      return;
    }
    if ((ev.ctrlKey || ev.metaKey) && !typing && ev.key.toLowerCase() === "y") { ev.preventDefault(); travel(future, past); return; }
    if (ev.key === "Escape" && held) { const k = held.key; release(); focusKey(k); return; }
    if (held && ["ArrowDown", "ArrowRight", "ArrowUp", "ArrowLeft"].includes(ev.key) && !typing) {
      const all = [...rootEl.querySelectorAll("[data-target].can")];
      if (!all.length) return;
      const i = all.indexOf(document.activeElement);
      const step = ev.key === "ArrowDown" || ev.key === "ArrowRight" ? 1 : -1;
      all[(i + step + all.length) % all.length].focus();
      ev.preventDefault();
    }
  });
  const focusKey = (k) => {
    if (!k) return;
    const e = rootEl.querySelector(`[data-key="${CSS.escape(k)}"]`);
    if (e) e.focus();
  };

  /** Something that can be picked up: by click, by Enter, or by dragging. */
  const pickable = (e, make) => {
    e.dataset.pick = "";
    e.addEventListener("pointerdown", (ev) => { if (!ev.target.matches("input, select, a, .x, .opn")) dragStart(ev, make()); });
    e.addEventListener("click", (ev) => {
      if (swallow) return;
      ev.stopPropagation();
      const h = make();
      if (held && held.key === h.key) { release(); return; }
      if (held && e.dataset.target !== undefined && fits(held, targets.get(e))) { finish(held, targets.get(e), e.dataset.key); return; }
      const first = pickUp(h);
      if (ev.detail === 0 && first) first.focus();      // from the keyboard
    });
    return e;
  };
  const asTarget = (e, t) => {
    e.dataset.target = "";
    targets.set(e, t);
    return e;
  };

  // ---------------------------------------------------------------- drawing blocks
  const SYM = { add: "+", sub: "−", mul: "×" };
  const WORDS = { pow: "to the power" };
  function field(node, f, loc, readonly, redraw) {
    const value = node[f.n];
    const text = f.type === "dates" ? value.join(", ") : f.type === "rows" ? null : value;
    if (readonly) {
      const t = f.type === "rows" ? value.map((r) => `${shown(r[1])} at ${shown(r[0])}`).join(", ")
        : f.type === "dates" ? value.map(shown).join(", ") : shown(value);
      return el("span", { class: "fld" }, el("span", { class: "lbl" }, f.label), el("b", {}, t));
    }
    const input = (val, label, parse) => el("input", {
      type: "text", inputmode: "decimal", value: val, "aria-label": label, autocomplete: "off",
      size: Math.max(3, Math.min(18, val.length + 1)), "data-key": `${loc.root}/${loc.path.join(".")}/${label}`,
      onchange: (ev) => {
        const v = parse(ev.target.value.trim().replace("−", "-"));
        if (v === null) {
          ev.target.setAttribute("aria-invalid", "true");
          message = `“${ev.target.value}” is not a valid ${f.label}. Use a number such as 100, 2.5 or 1/3${f.type === "date" || f.type === "dates" ? ", not negative" : ""}.`;
          showMessage();
          return;
        }
        message = "";
        commit(() => { getAt(loc)[f.n] = v; });
        render(ev.target.dataset.key);
      },
    });
    if (f.type === "rows") {
      const rows = () => clone(getAt(loc)[f.n]);
      return el("table", { class: "rows" }, el("tbody", {}, value.map((row, i) => el("tr", {},
        ["date", "amount"].map((w, j) => el("td", {}, el("span", { class: "lbl" }, j ? "pays" : "at"),
          input(row[j], `${w} of payment ${i + 1}`, (s) => {
            if (!(j ? B.isNum(s) : B.isDate(s))) return null;
            const r = rows(); r[i][j] = s; return r;
          })))))),
      el("tfoot", {}, el("tr", {}, el("td", { colspan: 2 },
        value.length < B.LIMITS.rows && el("button", { class: "mini", onclick: () => { commit(() => { const r = getAt(loc)[f.n]; const last = r[r.length - 1]; r.push([B.show(B.add(B.rat(last[0]), B.Q(1n))), last[1]]); }); render(); } }, "add a payment"),
        value.length > 1 && el("button", { class: "mini", onclick: () => { commit(() => { getAt(loc)[f.n].pop(); }); render(); } }, "remove the last")))));
    }
    return el("label", { class: "fld" }, el("span", { class: "lbl" }, f.label),
      input(text, f.label, (s) => {
        const v = f.type === "dates" ? s.split(/[\s,;]+/).filter(Boolean) : s;
        return B.fieldOk(f.type, v) ? v : null;
      }));
  }
  /** A block tree. `loc` is where it lives; readonly trees are pictures only. */
  function tree(node, sort, loc, readonly, label) {
    const where = loc && `${loc.root}/${loc.path.join(".")}`;
    if (node === null) {
      if (readonly) return el("span", { class: `slot ${sort} empty` }, label);
      const slot = el("button", { type: "button", class: `slot ${sort} empty`, "data-key": where,
        "aria-label": `empty slot: ${label}, takes ${sort === "payoff" ? "an amount" : "a contract"}` },
        el("span", {}, label), el("small", {}, sort === "payoff" ? "amount" : "contract"));
      return asTarget(slot, { kind: "slot", sort, loc });
    }
    const sp = B.SPEC[node.o];
    const kids = sp.fields.filter((f) => f.type === "payoff" || f.type === "contract");
    const vals = sp.fields.filter((f) => !(f.type === "payoff" || f.type === "contract"));
    const sub = (f) => tree(node[f.n], f.type, loc && { root: loc.root, path: loc.path.concat(f.n) }, readonly, f.label);
    const title = node.o === "scale" ? "times" : WORDS[node.o] || sp.title;
    const head = el(readonly ? "span" : "button", readonly ? { class: "head" } : { type: "button", class: "head", "data-key": where,
      "aria-label": `${title} block. Press Enter to pick it up, Delete to remove it.` }, title);
    if (!readonly) {
      pickable(head, () => ({ kind: "move", sort, loc, label: sp.title, key: where }));
      head.addEventListener("keydown", (ev) => {
        if (ev.key === "Delete" || ev.key === "Backspace") { ev.preventDefault(); commit(() => setAt(loc, null)); render(where); }
      });
    }
    const canOpen = !readonly && B.open(node) && node.o !== "call" && node.o !== "put";
    const tools = !readonly && el("span", { class: "tools" },
      (canOpen || node.o === "call" || node.o === "put") && el("button", { type: "button", class: "opn", title: "Show the blocks inside",
        onclick: () => { commit(() => setAt(loc, B.open(getAt(loc)))); render(where); } }, "open"),
      el("button", { type: "button", class: "x", "aria-label": `remove ${title}`, title: "Remove",
        onclick: () => { commit(() => setAt(loc, null)); render(where); } }, "×"));
    let body;
    if (node.o === "scale") body = [field(node, sp.fields[0], loc, readonly), el("span", { class: "sym" }, "×"), sub(sp.fields[1])];
    else if (SYM[node.o]) body = [sub(kids[0]), el("span", { class: "sym" }, SYM[node.o]), sub(kids[1])];
    else body = [...vals.map((f) => field(node, f, loc, readonly)), ...kids.map((f) => el("div", { class: "arg" }, el("span", { class: "lbl" }, f.label), sub(f)))];
    if (node.o === "lt") body = [sub(kids[0]), el("span", { class: "sym" }, "<"), sub(kids[1])];
    const e = el("div", { class: `blk ${sort} op-${node.o}${sp.group === "Ready-made" ? " made" : ""}` },
      el("div", { class: "bar" }, head, tools), body.length ? el("div", { class: "body" }, body) : null);
    return readonly ? e : asTarget(e, { kind: "slot", sort, loc });
  }

  // ---------------------------------------------------------------- words
  const words = (e) => {
    switch (e.o) {
      case "const": return shown(e.v);
      case "obs": return `S(${shown(e.t)})`;
      case "add": return `${words(e.a)} + ${words(e.b)}`;
      case "sub": return `${words(e.a)} − ${par(e.b)}`;
      case "mul": return `${par(e.a)} × ${par(e.b)}`;
      case "max": return `the larger of ${part(e.a)} and ${part(e.b)}`;
      case "min": return `the smaller of ${part(e.a)} and ${part(e.b)}`;
      case "lt": return `(1 if ${words(e.a)} < ${words(e.b)}, else 0)`;
      case "pow": return `${par(e.a)} to the power ${shown(e.p)}`;
      case "call": return `max(${words(e.u)} − ${shown(e.k)}, 0)`;
      case "put": return `max(${shown(e.k)} − ${words(e.u)}, 0)`;
      case "mean": return `the average of S at dates ${e.ts.map(shown).join(", ")}`;
      default: return "…";
    }
  };
  const part = (e) => e.o === "max" || e.o === "min" ? `(${words(e)})` : words(e);
  const par = (e) => ["const", "obs", "call", "put", "lt"].includes(e.o) ? words(e) : `(${words(e)})`;
  function sentences(c) {
    const at = (t) => `At date ${shown(t)} you receive`;
    const T = c.T;
    const K = c.K !== undefined && shown(c.K);
    switch (c.o) {
      case "pay": return [`${at(c.t)} ${words(c.e)}.`];
      case "both": return sentences(c.a).concat(sentences(c.b));
      case "scale": {
        const n = B.rat(c.c);
        const lead = B.cmp(n, B.Q(0n)) < 0 ? `You give (the opposite of) ${shown(c.c).replace("−", "")} times this: ` : `${shown(c.c)} times this: `;
        return sentences(c.a).map((s) => lead + s);
      }
      case "zeroCouponBond": return [`${at(T)} 1.`];
      case "forward": return [`${at(T)} the price minus ${K}. It is negative when the price is below ${K}.`];
      case "europeanCall": return [`${at(T)} the amount by which the price is above ${K}, or nothing.`];
      case "europeanPut": return [`${at(T)} the amount by which the price is below ${K}, or nothing.`];
      case "straddle": return [`A call and a put at ${K}: at date ${shown(T)} you receive the distance of the price from ${K}.`];
      case "strangle": return [`A put at ${shown(c.K1)} and a call at ${shown(c.K2)}, both at date ${shown(T)}.`];
      case "butterfly": return [`Calls at ${shown(c.K)} − ${shown(c.h)} and ${shown(c.K)} + ${shown(c.h)}, less two calls at ${shown(c.K)}, at date ${shown(T)}.`];
      case "cappedCall": return [`A call at ${shown(c.K1)}, less a call at ${shown(c.K2)}, at date ${shown(T)}.`];
      case "boxSpread": return [`A call spread and a put spread on the strikes ${shown(c.K1)} and ${shown(c.K2)}, at date ${shown(T)}.`];
      case "digitalCall": return [`${at(T)} 1 if the price is above ${K}, else nothing.`];
      case "assetOrNothingCall": return [`${at(T)} the price if it is above ${K}, else nothing.`];
      case "gapCall": return [`${at(T)} the price minus ${shown(c.K1)} if the price is above ${shown(c.K2)}, else nothing.`];
      case "forwardStartCall": return [`${at(T)} the amount by which the price is above ${shown(c.alpha)} times the price at date ${shown(c.t1)}, or nothing.`];
      case "arithAsianCall": return [`${at(T)} the amount by which the average price on the dates ${c.ts.map(shown).join(", ")} is above ${K}, or nothing.`];
      case "averageStrikeCall": return [`${at(T)} the amount by which the price is above its average on the dates ${c.ts.map(shown).join(", ")}, or nothing.`];
      case "geomAsianCall": return [`${at(T)} the amount by which the geometric average of the prices on the dates ${c.ts.map(shown).join(", ")} is above ${K}, or nothing.`];
      case "upAndIn": return [`${at(T)} ${words(c.f)}, only if the price was at or above ${shown(c.B)} on one of the dates ${[T, ...c.ts].map(shown).join(", ")}.`];
      case "upAndOut": return [`${at(T)} ${words(c.f)}, only if the price was below ${shown(c.B)} on all of the dates ${[T, ...c.ts].map(shown).join(", ")}.`];
      case "fixedFlows": return c.rows.map(([t, v]) => `${at(t)} ${shown(v)}.`);
      default: return [];
    }
  }

  // ---------------------------------------------------------------- pictures
  const constants = (e, out = []) => {
    if (e.o === "const") out.push(B.num(B.rat(e.v)));
    for (const f of B.SPEC[e.o].fields) if (f.type === "payoff") constants(e[f.n], out);
    return out;
  };
  const scale2 = (d0, d1, r0, r1) => (x) => r0 + (x - d0) / (d1 - d0 || 1) * (r1 - r0);
  const ticks = (lo, hi, n = 5) => {
    const raw = (hi - lo) / n || 1, mag = Math.pow(10, Math.floor(Math.log10(raw)));
    const step = [1, 2, 5, 10].map((m) => m * mag).find((s) => s >= raw);
    const out = [];
    for (let v = Math.ceil(lo / step) * step; v <= hi + step * 1e-9; v += step) out.push(Math.abs(v) < step * 1e-9 ? 0 : v);
    return out;
  };
  let probe = null;
  function payoffChart(one, hedge) {
    const legs = one.legs;
    const value = (x) => legs.reduce((s, l) => s + B.num(l.coef) * B.evalF(l.e, () => x), 0);
    const cuts = new Set([0]);
    legs.forEach((l) => constants(l.e).forEach((k) => { if (k > 0 && k <= 1e7) cuts.add(k); }));
    if (hedge.ok) hedge.hedge.calls.forEach(([k]) => { if (B.num(k) > 0) cuts.add(B.num(k)); });
    let marks = [...cuts].sort((a, b) => a - b);
    // constants that are far larger than the others are amounts, not prices
    const strikes = marks.filter((k) => k > 1.5);
    const top = strikes.length ? Math.min(strikes[strikes.length - 1], strikes[0] * 20) : 100;
    const hi = Math.max(top * 1.4, 1);
    marks = marks.filter((k) => k < hi).concat(hi);
    const parts = [];
    for (let i = 0; i + 1 < marks.length; i++) {
      const a = marks[i], b = marks[i + 1], eps = (b - a) * 1e-6;
      const pts = [];
      for (let j = 0; j <= 24; j++) {
        const x = a + eps + (b - a - 2 * eps) * j / 24;
        pts.push([x, value(x)]);
      }
      parts.push(pts);
    }
    const ys = parts.flat().map((p) => p[1]).filter(Number.isFinite);
    let lo = Math.min(0, ...ys), up = Math.max(0, ...ys);
    if (up - lo < 1e-9) up = lo + 1;
    const pad = (up - lo) * 0.1;
    lo -= pad; up += pad;
    const W = 520, Ht = 264, m = { l: 48, r: 14, t: 10, b: 46 };
    const X = scale2(0, hi, m.l, W - m.r), Y = scale2(lo, up, Ht - m.b, m.t);
    const svg = el("svg", { viewBox: `0 0 ${W} ${Ht}`, class: "chart", role: "img",
      "aria-label": `Payoff at date ${shown(one.T)} against the price` });
    for (const v of ticks(lo, up)) svg.append(el("line", { x1: m.l, x2: W - m.r, y1: Y(v), y2: Y(v), class: v === 0 ? "axis" : "grid" }),
      el("text", { x: m.l - 6, y: Y(v) + 4, "text-anchor": "end" }, fmt(v)));
    for (const v of ticks(0, hi)) svg.append(el("text", { x: X(v), y: Ht - 27, "text-anchor": "middle" }, fmt(v)));
    svg.append(el("text", { x: W - m.r, y: Ht - 4, "text-anchor": "end", class: "axis-title" }, `price S at date ${shown(one.T)}`));
    let prev = null;
    for (const pts of parts) {
      let d = "";
      // a jump ends one stroke and starts the next
      const jump = prev && Math.abs(prev[1] - pts[0][1]) > (up - lo) * 0.004;
      if (prev && !jump) d = `M${X(prev[0])},${Y(prev[1])}L`;
      else d = "M";
      d += pts.map((p) => `${X(p[0]).toFixed(2)},${Y(p[1]).toFixed(2)}`).join("L");
      svg.append(el("path", { d, class: "line" }));
      if (jump) svg.append(el("circle", { cx: X(prev[0]), cy: Y(prev[1]), r: 2.5, class: "end" }),
        el("circle", { cx: X(pts[0][0]), cy: Y(pts[0][1]), r: 2.5, class: "end" }));
      prev = pts[pts.length - 1];
    }
    const x0 = probe !== null && probe <= hi ? probe : Math.round(top * 1.1 * 100) / 100;
    const cross = el("line", { y1: m.t, y2: Ht - m.b, class: "cross" }), dot = el("circle", { r: 4, class: "dot" });
    const out = el("output", { class: "readout" });
    const slider = el("input", { type: "range", min: 0, max: hi, step: hi / 400, value: x0, "aria-label": "price to read the payoff at" });
    const read = (x) => {
      probe = x;
      const y = value(x);
      cross.setAttribute("x1", X(x)); cross.setAttribute("x2", X(x));
      dot.setAttribute("cx", X(x)); dot.setAttribute("cy", Y(y));
      out.textContent = `If the price is ${fmt(x)}, you receive ${fmt(y)}.`;
    };
    svg.append(cross, dot);
    read(x0);
    slider.addEventListener("input", () => read(Number(slider.value)));
    svg.addEventListener("pointermove", (ev) => {
      const r = svg.getBoundingClientRect();
      const x = scale2(m.l, W - m.r, 0, hi)((ev.clientX - r.left) / r.width * W);
      if (x >= 0 && x <= hi) { read(x); slider.value = x; }
    });
    return el("div", {}, svg, slider, out);
  }

  let path = new Map(), rate = 0.05;
  function scenarioEditor(product) {
    const flows0 = B.legs(B.raw(product));
    const dates = new Set();
    flows0.forEach((l) => { dates.add(B.num(B.rat(l.t))); B.obsDates(l.e).forEach((t) => dates.add(B.num(B.rat(t)))); });
    const ds = [...dates].sort((a, b) => a - b);
    const consts = flows0.flatMap((l) => constants(l.e)).filter((k) => k >= 20 && k <= 1e6);
    const mid = consts.length ? consts.reduce((s, k) => s + k, 0) / consts.length : 100;
    const hi = Math.max(mid * 2, ...ds.map((t) => (path.get(t) || 0) * 1.1));
    ds.forEach((t, i) => { if (!path.has(t)) path.set(t, Math.round(mid * [1, 1.12, 0.94, 1.2, 1.05][i % 5])); });
    const W = 520, Ht = 244, m = { l: 44, r: 16, t: 12, b: 46 };
    const last = ds[ds.length - 1] || 1;
    const X = scale2(0, last, m.l, W - m.r), Y = scale2(0, hi, Ht - m.b, m.t);
    const svg = el("svg", { viewBox: `0 0 ${W} ${Ht}`, class: "chart path", role: "group", "aria-label": "price path; drag a point up or down" });
    for (const v of ticks(0, hi)) svg.append(el("line", { x1: m.l, x2: W - m.r, y1: Y(v), y2: Y(v), class: v === 0 ? "axis" : "grid" }),
      el("text", { x: m.l - 6, y: Y(v) + 4, "text-anchor": "end" }, fmt(v)));
    for (const t of ds) svg.append(el("text", { x: X(t), y: Ht - 27, "text-anchor": "middle" }, fmt(t)));
    svg.append(el("text", { x: W - m.r, y: Ht - 4, "text-anchor": "end", class: "axis-title" }, "date"));
    const line = el("path", { class: "line" });
    svg.append(line);
    const table = el("div", { class: "flows" });
    const dots = [], inputs = [];
    const update = () => {
      line.setAttribute("d", "M" + ds.map((t) => `${X(t)},${Y(path.get(t))}`).join("L"));
      ds.forEach((t, i) => {
        dots[i].setAttribute("cy", Y(path.get(t)));
        dots[i].setAttribute("aria-valuenow", path.get(t));
        if (document.activeElement !== inputs[i]) inputs[i].value = path.get(t);
      });
      const flows = B.cashflows(product, (t) => path.get(t));
      const byDate = new Map();
      flows.forEach((f) => byDate.set(f.t, (byDate.get(f.t) || 0) + f.amount));
      const rows = [...byDate].sort((a, b) => a[0] - b[0]);
      const pv = rows.reduce((s, [t, a]) => s + Math.exp(-rate * t) * a, 0);
      table.replaceChildren(el("table", { class: "data" },
        el("thead", {}, el("tr", {}, ["date", "you receive", "discounted to today"].map((h) => el("th", {}, h)))),
        el("tbody", {}, rows.map(([t, a]) => el("tr", {}, el("td", {}, fmt(t)), el("td", {}, fmt(a)), el("td", {}, fmt(Math.exp(-rate * t) * a))))),
        el("tfoot", {}, el("tr", {}, el("th", { colspan: 2 }, "present value on this path"), el("th", {}, fmt(pv))))));
    };
    const set = (t, v) => { path.set(t, Math.max(0, Math.min(hi, Math.round(v * 100) / 100))); update(); };
    ds.forEach((t, i) => {
      const dot = el("circle", { cx: X(t), r: 8, class: "handle", tabindex: 0, role: "slider", "aria-label": `price at date ${fmt(t)}`,
        "aria-valuemin": 0, "aria-valuemax": hi });
      dot.addEventListener("keydown", (ev) => {
        const d = { ArrowUp: 1, ArrowDown: -1, PageUp: 10, PageDown: -10 }[ev.key];
        if (d) { ev.preventDefault(); set(t, path.get(t) + d * hi / 200); }
      });
      dot.addEventListener("pointerdown", (ev) => {
        ev.preventDefault();
        dot.setPointerCapture(ev.pointerId);
        const move = (e) => {
          const r = svg.getBoundingClientRect();
          set(t, scale2(Ht - m.b, m.t, 0, hi)((e.clientY - r.top) / r.height * Ht));
        };
        const up = () => { dot.removeEventListener("pointermove", move); dot.removeEventListener("pointerup", up); };
        dot.addEventListener("pointermove", move);
        dot.addEventListener("pointerup", up);
      });
      dots.push(dot);
      svg.append(dot);
      inputs.push(el("input", { type: "number", step: "any", min: 0, "aria-label": `price at date ${fmt(t)}`,
        oninput: (ev) => { const v = Number(ev.target.value); if (Number.isFinite(v) && v >= 0) { path.set(t, v); update(); } } }));
    });
    const out = el("output", {}, `${fmt(rate * 100)}%`);
    const slider = el("input", { type: "range", min: -0.02, max: 0.15, step: 0.0025, value: rate, "aria-label": "flat interest rate",
      oninput: (ev) => { rate = Number(ev.target.value); out.textContent = `${fmt(rate * 100)}%`; update(); } });
    const node = el("div", {}, svg,
      el("div", { class: "prices" }, ds.map((t, i) => el("label", {}, el("span", {}, `S(${fmt(t)})`), inputs[i]))),
      el("label", { class: "rate" }, el("span", {}, "flat interest rate"), slider, out), table);
    update();
    return node;
  }

  // ---------------------------------------------------------------- hedge blocks
  function hedgeBlocks(h) {
    const T = shown(h.T);
    const item = (units, what) => el("div", { class: "blk contract fixed" }, el("div", { class: "bar" }, el("span", { class: "head" }, "times")),
      el("div", { class: "body" }, el("b", {}, shown(B.show(units))), el("span", { class: "sym" }, "×"),
        el("div", { class: "blk contract fixed made" }, el("div", { class: "bar" }, el("span", { class: "head" }, what)))));
    const items = [];
    if (h.hedge.a.n !== 0n) items.push(item(h.hedge.a, `bond paying 1 at date ${T}`));
    if (h.hedge.b.n !== 0n) items.push(item(h.hedge.b, `the asset, delivered at date ${T}`));
    for (const [k, w] of h.hedge.calls) items.push(item(w, `call, strike ${shown(B.show(k))}, date ${T}`));
    return items.length ? items : [el("p", {}, "The empty position: the product pays nothing.")];
  }

  // ---------------------------------------------------------------- theorems and files
  const declLink = (name) => {
    const full = "MathFinLib." + name;
    const short = name.replace(/^Contracts\./, "");
    return urls[full] ? el("a", { href: base + urls[full], class: "decl-ref" }, short) : el("code", {}, short);
  };
  const copy = (text, button) => {
    const done = () => { const was = button.textContent; button.textContent = "Copied"; setTimeout(() => { button.textContent = was; }, 1200); };
    if (navigator.clipboard) navigator.clipboard.writeText(text).then(done, () => { button.textContent = "Select the text to copy it"; });
    else button.textContent = "Select the text to copy it";
  };
  const fileBox = (text, name) => el("section", { class: "panel leanfile" },
    el("h2", {}, "The Lean file"),
    el("p", { class: "honest" }, "The theorems are proved in the library. This page wrote the file below for your blocks and has not run it. To check it, run it with Lean in a project that depends on MathFinLib."),
    el("p", {},
      el("button", { type: "button", class: "btn", onclick: (ev) => copy(text, ev.target) }, "Copy"), " ",
      el("button", { type: "button", class: "btn", onclick: () => {
        const url = URL.createObjectURL(new Blob([text], { type: "text/plain" }));
        const a = el("a", { href: url, download: name });
        document.body.append(a); a.click(); a.remove();
        URL.revokeObjectURL(url);
      } }, "Download"), " ", el("span", { class: "muted" }, `${text.split("\n").length - 1} lines`)),
    el("pre", { tabindex: 0, "aria-label": "Lean source" }, text));

  function productResults() {
    const p = state.product;
    const missing = B.holes(p);
    if (missing) return [el("section", { class: "panel" }, el("h2", {}, "Not finished"),
      el("p", {}, `${missing === 1 ? "One slot is" : missing + " slots are"} empty. Fill ${missing === 1 ? "it" : "them"} to see the term sheet, the picture and the theorems.`))];
    let claims, h, one;
    try { claims = B.claims(p); h = B.hedge(p); one = B.oneDate(p); }
    catch (e) { return [el("section", { class: "panel" }, el("h2", {}, "Too large"), el("p", {}, "These blocks are more than the page can compute with."))]; }
    const sheet = el("section", { class: "panel" }, el("h2", {}, "Term sheet"),
      el("ol", { class: "sheet" }, sentences(p).map((s) => el("li", {}, s))),
      el("p", { class: "muted" }, "S(t) is the price of one asset at date t. A negative amount means you pay."));
    const picture = el("section", { class: "panel" }, el("h2", {}, one.ok ? "Payoff" : "Try a price path"),
      one.ok ? payoffChart(one, h) : scenarioEditor(p));
    const hedge = el("section", { class: "panel" }, el("h2", {}, "Hedge"),
      h.ok ? [el("p", {}, "Hold this from today. When the price at the payment date is not negative, it pays what the product pays."),
        el("div", { class: "hedge" }, hedgeBlocks(h)),
        el("p", { class: "muted" }, "Computed here in exact fractions, by a copy of the library’s compiler ", declLink("Contracts.Payoff.staticHedge"), ".")]
        : el("p", {}, `No hedge from the library’s compiler: ${h.why}.`));
    const proved = el("section", { class: "panel claims" }, el("h2", {}, "Theorems that apply to this product"),
      claims.yes.map((c) => el("details", { class: "claim" },
        el("summary", {}, c.title),
        el("p", {}, c.says),
        c.needs.length ? el("p", { class: "needs" }, "Assumes: " + c.needs.join("; ") + ".") : null,
        el("p", { class: "uses" }, "Library: ", c.uses.flatMap((u, i) => [i ? ", " : "", declLink(u)])),
        el("pre", {}, c.lean))),
      el("h3", {}, "Do not apply"),
      el("ul", { class: "not" }, claims.no.map((c) => el("li", {}, el("b", {}, c.title + ". "), c.why))));
    return [el("div", { class: "two" }, el("div", {}, sheet, hedge), picture), proved, fileBox(B.leanFile(p), "BuiltProduct.lean")];
  }

  // ---------------------------------------------------------------- the proof tab
  function proofTree(t, kids) {
    const goal = el("div", { class: "goal" },
      tree(t.goal.l, "contract", null, true, "contract"), el("span", { class: "equiv", title: "pays the same on every path" }, "≈"),
      tree(t.goal.r, "contract", null, true, "contract"));
    const key = "proof/" + kids.join(".");
    if (!t.node) {
      const slot = el("button", { type: "button", class: "slot step empty", "data-key": key, "aria-label": "empty proof slot" }, "a proof step goes here");
      return el("div", { class: "pf open" }, goal, asTarget(slot, { kind: "proof", kids }));
    }
    const step = B.STEPS[t.node.s];
    const extra = [];
    if (step.needsMiddle) {
      const loc = { root: "mid:" + kids.join("."), path: [] };
      extra.push(el("div", { class: "arg" }, el("span", { class: "lbl" }, "middle"),
        tree(t.node.mid ?? null, "contract", loc, false, "middle"),
        !t.node.mid && ["left", "right"].map((side) => el("button", { type: "button", class: "mini", "data-key": key + "/" + side,
          onclick: () => { commit(() => setAt(loc, clone(side === "left" ? t.goal.l : t.goal.r))); render("mid:" + kids.join(".") + "/"); } },
          `start from the ${side} side`))));
    }
    if (step.needsChoice) extra.push(el("label", { class: "fld" }, el("span", { class: "lbl" }, "open"),
      el("select", { "data-key": key + "/choice", onchange: (ev) => { commit(() => { const n = proofNode(kids); n.choice = ev.target.value; n.kids = []; }); render(key + "/choice"); } },
        step.needsChoice.filter((op) => step.apply(t.goal, null, op).ok).map((op) => el("option", { value: op, selected: op === t.node.choice }, B.SPEC[op].title)))));
    const head = el("div", { class: "bar" }, el("span", { class: "head" }, step.title),
      el("span", { class: "tools" }, el("button", { type: "button", class: "x", "data-key": key, "aria-label": "remove this step", title: "Remove",
        onclick: () => { removeStep(kids); render(key); } }, "×")));
    return el("div", { class: "pf" + (t.open ? " open" : " closed") }, goal,
      el("div", { class: "blk step" }, head,
        extra.length ? el("div", { class: "body" }, extra) : null,
        t.error ? el("p", { class: "why", role: "status" }, t.error) : null,
        t.res && t.res.ok && step.decls.length ? el("p", { class: "uses" }, "Library: ", step.decls.map(declLink)) : null),
      t.kids ? el("div", { class: "sub" }, t.kids.map((k, i) => proofTree(k, kids.concat(i)))) : null);
  }
  function proofTab() {
    const q = state.proof;
    const puzzle = B.PUZZLES.find((p) => p.id === q.puzzle);
    const chooser = el("div", { class: "puzzles", role: "group", "aria-label": "puzzles" },
      B.PUZZLES.map((p) => el("button", { type: "button", class: "btn", "aria-pressed": String(p.id === q.puzzle), "data-key": "puzzle/" + p.id,
        onclick: () => { commit(() => { state.proof = fromPuzzle(p); }); render("puzzle/" + p.id); } }, p.title)),
      el("button", { type: "button", class: "btn", "aria-pressed": String(q.puzzle === "own"), "data-key": "puzzle/own",
        onclick: () => { commit(() => { state.proof = { puzzle: "own", l: clone(q.l), r: clone(q.r), tree: null }; }); render("puzzle/own"); } }, "Your own goal"));
    const ready = !B.holes(q.l) && !B.holes(q.r);
    const own = !puzzle && el("section", { class: "panel" }, el("h2", {}, "Goal"),
      el("p", {}, "Build two contracts. The goal is that they pay the same on every price path, for every discount function."),
      el("div", { class: "goal edit" }, tree(q.l, "contract", { root: "l", path: [] }, false, "left side"), el("span", { class: "equiv" }, "≈"),
        tree(q.r, "contract", { root: "r", path: [] }, false, "right side")));
    let proof, file = null;
    if (!ready) proof = el("p", {}, "Fill both sides of the goal to start.");
    else {
      let t;
      try {
        t = B.check({ l: q.l, r: q.r }, q.tree);
        proof = proofTree(t, []);
        if (!t.open) file = fileBox(B.proofFile({ l: q.l, r: q.r }, q.tree), "BuiltProof.lean");
      } catch (e) { proof = el("p", {}, "These blocks are more than the page can compute with."); }
      if (t && !t.open) proof = [el("p", { class: "complete", role: "status" }, "Every slot is filled. The page wrote the proof below; Lean has the last word on it."), proof];
    }
    return [chooser, puzzle ? el("p", { class: "say" }, puzzle.say,
      B.shortcuts(puzzle).length ? el("span", { class: "ink2" }, " Steps that settle it alone are put away here: " +
        B.shortcuts(puzzle).map((s) => `“${B.STEPS[s].title}”`).join(" and ") + ".") : null) : null, own,
      el("section", { class: "panel proof" }, el("h2", {}, "Proof"), proof), file];
  }

  // ---------------------------------------------------------------- palette and page
  let group = null;
  function palette() {
    const chip = (label, cls, key, make, title) => {
      const b = el("button", { type: "button", class: "chip-blk " + cls, "data-key": key, title }, label);
      return pickable(b, make);
    };
    const groups = [];
    const puzzle = B.PUZZLES.find((p) => p.id === state.proof.puzzle);
    const away = puzzle ? B.shortcuts(puzzle) : [];
    if (state.tab === "proof") groups.push(["Proof steps", Object.entries(B.STEPS).filter(([s]) => !away.includes(s)).map(([s, st]) =>
      chip(st.title, "step", "step/" + s, () => ({ kind: "step", s, label: st.title, key: "step/" + s }), st.gives))]);
    const names = [...new Set(Object.values(B.SPEC).map((s) => s.group))];
    for (const g of names) groups.push([g, Object.entries(B.SPEC).filter(([, s]) => s.group === g).map(([op, s]) =>
      chip(s.title, s.sort, "pal/" + op, () => ({ kind: "new", op, label: s.title, key: "pal/" + op })))]);
    if (!groups.some(([g]) => g === group)) group = groups[0][0];
    return el("aside", { class: "palette", "aria-label": "blocks" },
      el("div", { class: "groups" }, groups.map(([g]) => el("button", { type: "button", class: "group", "aria-pressed": String(g === group), "data-key": "group/" + g,
        onclick: () => { group = g; render("group/" + g); } }, g))),
      groups.map(([g, chips]) => el("div", { class: "set" + (g === group ? " on" : "") }, el("h3", {}, g), el("div", { class: "chips-blk" }, chips))),
      el("p", { class: "shapes muted" }, el("span", { class: "chip-blk payoff demo" }, "amount"), " ", el("span", { class: "chip-blk contract demo" }, "contract")));
  }
  function showMessage() {
    const m = document.getElementById("mfb-msg");
    if (m) { m.textContent = message; m.hidden = !message; }
  }
  function render(refocus) {
    const active = document.activeElement;
    const key = refocus || (active && rootEl.contains(active) ? active.dataset.key : null);
    const y = scrollY;
    const tab = (id, label) => el("button", { type: "button", role: "tab", "aria-selected": String(state.tab === id), "data-key": "tab/" + id,
      onclick: () => { if (state.tab !== id) { state.tab = id; group = null; held = null; message = ""; writeHash(); render("tab/" + id); } } }, label);
    const examples = state.tab === "product" && el("select", { "aria-label": "start from an example", "data-key": "example", onchange: (ev) => {
      const x = B.EXAMPLES.find((e) => e.id === ev.target.value);
      if (x) { commit(() => { state.product = clone(x.product); }); path = new Map(); probe = null; render("example"); }
    } }, el("option", { value: "" }, "Examples…"), B.EXAMPLES.map((e) => el("option", { value: e.id }, e.title)));
    const bar = el("div", { class: "toolbar" },
      el("div", { class: "tabs", role: "tablist" }, tab("product", "Product"), tab("proof", "Proof")),
      examples,
      el("button", { type: "button", class: "btn", disabled: !past.length, "data-key": "undo", onclick: () => travel(past, future) }, "Undo"),
      el("button", { type: "button", class: "btn", disabled: !future.length, "data-key": "redo", onclick: () => travel(future, past) }, "Redo"),
      state.tab === "product" && el("button", { type: "button", class: "btn", "data-key": "clear", onclick: () => { commit(() => { state.product = null; }); render("product/"); } }, "Clear"),
      el("button", { type: "button", class: "btn", "data-key": "link", onclick: (ev) => { writeHash(); copy(location.href, ev.target); } }, "Copy link"));
    const msg = el("p", { id: "mfb-msg", class: "msg", role: "alert", hidden: !message }, message);
    const trash = el("button", { type: "button", class: "trash", "data-key": "trash" }, "Remove it");
    asTarget(trash, { kind: "trash" });
    const hand = el("div", { id: "mfb-hand", class: "hand", role: "status", hidden: true }, el("span", {}), trash,
      el("button", { type: "button", class: "btn x", onclick: release }, "Cancel"));
    const work = state.tab === "product"
      ? [el("section", { class: "panel canvas" }, el("h2", {}, "Product"), tree(state.product, "contract", { root: "product", path: [] }, false, "start with a contract block")), ...productResults()]
      : proofTab();
    rootEl.replaceChildren(bar, el("div", { class: "layout" }, palette(), el("div", { class: "work" }, msg, work)), hand);
    if (held) markTargets(held);
    scrollTo(scrollX, y);
    focusKey(key);
  }

  addEventListener("hashchange", () => { readHash(); render(); });
  readHash();
  render();
})();
