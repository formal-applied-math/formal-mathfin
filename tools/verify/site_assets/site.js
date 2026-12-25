// MathFinLib documentation site: menu, theme, search, math and filters. Every page reads without it.
(() => {
  const base = document.body.dataset.base || "";
  const root = document.documentElement;

  // ---------------------------------------------------------------- theme (read in <head>)
  const themeBtn = document.getElementById("theme");
  if (themeBtn) themeBtn.addEventListener("click", () => {
    const dark = matchMedia("(prefers-color-scheme: dark)").matches;
    const next = (root.dataset.theme || (dark ? "dark" : "light")) === "dark" ? "light" : "dark";
    root.dataset.theme = next;
    try { localStorage.setItem("mf-theme", next); } catch (_) {}
  });

  // ---------------------------------------------------------------- menu: close on Escape or outside
  const menus = [...document.querySelectorAll("details.menu")];
  const closeMenus = (but) => menus.forEach((m) => { if (m !== but) m.open = false; });
  document.addEventListener("click", (e) => closeMenus(e.target.closest("details.menu")));
  menus.forEach((m) => m.addEventListener("keydown", (e) => {
    if (e.key === "Escape") { m.open = false; m.querySelector("summary").focus(); }
  }));

  // ---------------------------------------------------------------- math
  const renderMath = (el) => {
    if (window.renderMathInElement) {
      renderMathInElement(el, {
        delimiters: [{ left: "$$", right: "$$", display: true }, { left: "$", right: "$", display: false }],
        throwOnError: false, ignoredTags: ["script", "noscript", "style", "textarea", "pre", "code"],
      });
    }
  };
  const mathReady = () => document.querySelectorAll("[data-math]").forEach((el) => {
    const folded = el.closest("details:not([open])");     // typeset a closed entry when it opens
    if (folded) folded.addEventListener("toggle", () => renderMath(el), { once: true });
    else renderMath(el);
  });
  if (document.readyState === "complete") mathReady(); else addEventListener("load", mathReady);

  // ---------------------------------------------------------------- a link to a closed entry opens it
  const openTarget = () => {
    const el = location.hash && document.getElementById(decodeURIComponent(location.hash.slice(1)));
    if (el && el.tagName === "DETAILS") { el.open = true; el.scrollIntoView(); }
  };
  addEventListener("hashchange", openTarget);
  openTarget();

  // ---------------------------------------------------------------- filter a list in place
  document.querySelectorAll("input[data-filter]").forEach((box) => {
    const scope = document.querySelector(box.dataset.filter);
    const items = [...scope.querySelectorAll("[data-text]")];
    const sections = [...scope.querySelectorAll("section")];
    const count = document.createElement("p");
    count.className = "muted"; count.setAttribute("role", "status");
    box.after(count);
    box.addEventListener("input", () => {
      const t = box.value.toLowerCase().trim();
      let n = 0;
      items.forEach((el) => { el.hidden = Boolean(t) && !el.dataset.text.includes(t); n += !el.hidden; });
      sections.forEach((s) => { s.hidden = Boolean(t) && !s.querySelector("[data-text]:not([hidden])"); });
      count.textContent = t ? (n ? `${n} shown` : "Nothing matches.") : "";
    });
  });

  // ---------------------------------------------------------------- the corpus, filtered across areas
  const form = document.getElementById("corpus-filter");
  if (form) {
    const out = document.getElementById("corpus-results");
    const overview = document.getElementById("corpus-areas");
    const { a, s, q } = form.elements;
    const names = Object.fromEntries([...a.options].map((o) => [o.value, o.text]));
    const statuses = Object.fromEntries([...s.options].map((o) => [o.value, o.text]));
    let data = null, shown = 0, hits = [];
    const make = (tag, cls, text) => {
      const el = document.createElement(tag);
      if (cls) el.className = cls;
      if (text) el.textContent = text;
      return el;
    };
    const more = () => {
      out.querySelector("button")?.remove();
      hits.slice(shown, shown + 100).forEach((r) => {
        const div = make("div", "entry");
        const eid = make("div", "eid", `${r.i} · ${names[r.a]} · ${statuses[r.s] || r.s}`);
        r.m.forEach((m) => {
          const link = make("a", "", m.slice(m.lastIndexOf(".") + 1));
          link.href = `${base}m/${m}.html`;
          eid.append(" · ", link);
        });
        div.append(eid, make("div", "ename", r.n), make("p", "", r.d));
        out.append(div);
      });
      shown = Math.min(shown + 100, hits.length);
      if (shown < hits.length) {
        const b = make("button", "more", `Show more (${hits.length - shown} left)`);
        b.type = "button"; b.onclick = more;
        out.append(b);
      }
    };
    const apply = async () => {
      const text = q.value.toLowerCase().trim();
      const params = new URLSearchParams();
      for (const [k, v] of [["a", a.value], ["s", s.value], ["q", text]]) if (v) params.set(k, v);
      history.replaceState(null, "", params.size ? `?${params}` : location.pathname + location.hash);
      out.textContent = "";
      overview.hidden = params.size > 0;
      if (!params.size) return;
      try { data = data || await (await fetch(`${base}corpus.json`)).json(); }
      catch (_) { out.textContent = "The entries could not be loaded. Open an area below."; overview.hidden = false; return; }
      if (q.value.toLowerCase().trim() !== text) return;
      hits = data.filter((r) => (!a.value || r.a === a.value) && (!s.value || r.s === s.value)
        && (!text || `${r.i} ${r.n} ${r.d}`.toLowerCase().includes(text)));
      shown = 0;
      out.textContent = "";
      out.append(make("p", "muted", hits.length === 1 ? "1 entry" : `${hits.length} entries`));
      more();
    };
    const start = new URLSearchParams(location.search);
    a.value = start.get("a") || ""; s.value = start.get("s") || ""; q.value = start.get("q") || "";
    form.addEventListener("input", apply);
    form.addEventListener("submit", (e) => e.preventDefault());
    if (start.size) apply();
  }

  // ---------------------------------------------------------------- search
  const box = document.getElementById("q");
  const out = document.getElementById("results");
  const status = document.getElementById("q-status");
  let rows = null, sel = -1, hits = [];
  const load = async () => rows || (rows = await (await fetch(base + "search.json")).json());
  const score = (r, terms, raw) => {
    const n = r.n.toLowerCase(), short = n.slice(n.lastIndexOf(".") + 1);
    let s = 0;
    for (const t of terms) {
      if (short === t) s += 100; else if (short.startsWith(t)) s += 40;
      else if (n.includes(t)) s += 20; else if (r.h.includes(t)) s += 2;
      else return -1;
    }
    if (short === raw) s += 200;
    if (r.k === "theorem" || r.k === "def" || r.k === "structure") s += 3;
    return s - n.length / 200;
  };
  const show = () => {
    out.innerHTML = "";
    hits.forEach((r, i) => {
      const a = document.createElement("a");
      a.href = base + r.u; if (i === sel) a.className = "sel";
      const nm = document.createElement("div"); nm.className = "r-name"; nm.textContent = r.n;
      const md = document.createElement("div"); md.className = "r-mod"; md.textContent = r.k + " · " + r.m;
      a.append(nm, md);
      if (r.d) { const dd = document.createElement("div"); dd.className = "r-doc"; dd.textContent = r.d; a.append(dd); }
      out.append(a);
    });
    out.classList.toggle("open", hits.length > 0);
    out.querySelector(".sel")?.scrollIntoView({ block: "nearest" });
  };
  if (box && out) {
    box.addEventListener("input", async () => {
      const raw = box.value.trim().toLowerCase();
      const terms = raw.split(/\s+/).filter(Boolean);
      if (!terms.length) { hits = []; status.textContent = ""; show(); return; }
      let all;
      try { all = await load(); } catch (_) { status.textContent = "Search could not be loaded."; return; }
      if (box.value.trim().toLowerCase() !== raw) return;
      hits = all.map((r) => [score(r, terms, raw), r]).filter(([s]) => s >= 0)
        .sort((a, b) => b[0] - a[0]).slice(0, 40).map(([, r]) => r);
      sel = hits.length ? 0 : -1; show();
      status.textContent = hits.length ? `${hits.length} results, use the arrow keys` : "No results";
    });
    box.addEventListener("keydown", (e) => {
      if (e.key === "ArrowDown") { sel = Math.min(sel + 1, hits.length - 1); show(); e.preventDefault(); }
      else if (e.key === "ArrowUp") { sel = Math.max(sel - 1, 0); show(); e.preventDefault(); }
      else if (e.key === "Enter" && hits[sel]) { location.href = base + hits[sel].u; }
      else if (e.key === "Escape") { box.blur(); out.classList.remove("open"); }
    });
    document.addEventListener("keydown", (e) => {
      if (e.key === "/" && !/input|textarea|select/i.test(document.activeElement.tagName)) {
        box.focus(); e.preventDefault();
      }
    });
    document.addEventListener("click", (e) => { if (!e.target.closest(".search")) out.classList.remove("open"); });
  }
})();
