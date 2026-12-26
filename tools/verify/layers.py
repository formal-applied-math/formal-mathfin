"""The layers of the library and the direction its imports point
(docs/specs/2026-11-07-one-trunk-design.md, §3 I4).

    Probability/  →  Contracts/  →  Pricing/  →  the limbs: Models/ Risk/ Choice/ Insurance/ Markets/

A module imports Mathlib, BrownianMotion, its own layer and the layers before it. A limb imports
another limb only through a declared edge, named with the reason it exists. The edges form a
DAG, with `Models/` at its foot: the models are what the other limbs price, discount or measure
with.

``against_direction`` lists the imports that break the rule; their number is the ratchet count
``layer_violations`` (``tools/verify/ratchet.py``), which falls to zero.

Pure stdlib; safe on the host.
"""

from __future__ import annotations

from collections.abc import Iterable

from . import library

CORE = ("Probability", "Contracts", "Pricing")
LIMBS = ("Models", "Risk", "Choice", "Insurance", "Markets")
LAYERS = CORE + LIMBS

# limb → limb, and why
EDGES: dict[tuple[str, str], str] = {
    ("Markets", "Models"): "an AMM position or a lending rate is priced or discounted in a model",
    ("Insurance", "Models"): "premiums are discounted on a rate curve; survival is a credit intensity",
    ("Insurance", "Risk"):
        "a premium principle is a risk measure; a rating chain gives a survival function",
    ("Insurance", "Choice"):
        "the Bühlmann credibility model is Sharpe's single-index model and its factor a CAPM beta",
    ("Risk", "Models"): "the risk of a position is the law of its value in a model",
    ("Risk", "Choice"):
        "risk allocation is portfolio variance; entropic risk and exponential hedging are "
        "exponential-utility problems",
    ("Markets", "Risk"):
        "a position's historical-simulation VaR is a risk measure of its scenario losses",
}

# Towers: a family of modules too large for one folder is sorted into role folders, and the order
# below says which folder may import which. An import inside a tower points to the same folder or
# an earlier one in the tower's list (`folder_against_order`; `tests/test_architecture.py`).
_AM = "MathFinLib.Models.BlackScholes.American"
FOLDER_ORDERS: dict[str, tuple[tuple[str, ...], str]] = {
    "MathFinLib.Models.ModelFree.SVI": (
        ("Parametrisation", "Certificate", "Durrleman", "SigmaZero", "Market"),
        "the parametrisation feeds the polynomial-sign certificate; the Durrleman condition and its "
        "Black-Scholes bridge use the certificate's domain formula; the sigma = 0 slice and the "
        "extended formula use that bridge; the market realisation uses the extended formula"),
    f"{_AM}.Stopping": (
        ("Value", "Grid", "Verification", "Heat", "Brownian", "Classical", "Localization",
         "UsualFiltration", "Canonical", "HeatPricing", "Bermudan", "Optimality", "Regularity",
         "Smoothness", "Perpetual"),
        "the stopping value and its grids, the verification toolkit, heat flow and the Brownian "
        "model are the foundations; the classical free-boundary candidate and its local "
        "verification build on them; the usual-filtration value defines the canonical price; the "
        "heat-flow pricing, Bermudan approximation, contact-rule optimality and the regularity "
        "of the price and its boundary consume it; the smooth price uses the regularity layer, "
        "and the perpetual put takes the supremum over "
        "horizons and uses the regularity layer's stationary cap"),
    f"{_AM}.Hypertranscendence": (
        ("Foundation", "Balance", "Edge", "Wall", "Packet", "Boundary"),
        "the normalized price and its analytic groundwork supply the balance and edge estimates; "
        "the wall continuation and packet analysis feed the physical boundary theorem",
    ),
    f"{_AM}.Boundary": (
        ("Problem", "Obstacle", "Monotonicity", "Comparison", "Speed"),
        "the free-boundary problem comes first; the obstacle comparison and the near-expiry "
        "barrier use it; time monotonicity uses the obstacle comparison; the comparison argument "
        "assembles both; the strict boundary speed concludes"),
}


# Stage chains: for a tower folder with an entry below, the chain is derived from the import
# graph as each module's longest-path depth (`file_chain`): a module sits after everything it
# imports inside the folder, so a new module joins at its depth and no list carries it. The
# entry is the chain's stage caption, one sentence on why the stages run that way; the check
# verifies caption coverage and that each dependency precedes its consumer
# (`tests/test_architecture.py`). Cross-folder direction still follows `FOLDER_ORDERS`.
_SVI = "MathFinLib.Models.ModelFree.SVI"
_ST = f"{_AM}.Stopping"
_BD = f"{_AM}.Boundary"
STAGE_CAPTIONS: dict[str, str] = {
    f"{_SVI}.Certificate":
        "the matrix and polynomial toolkits come first; the cleared signature and the parameter "
        "polynomials feed the sign formula; its degree and signature programs combine into the "
        "finite certificate, which yields the domain formula",
    f"{_SVI}.Durrleman":
        "the Black smile defines the total variance; call convexity reads the Durrleman condition "
        "off it; the bridge to Black-Scholes prices concludes",
    f"{_SVI}.SigmaZero":
        "the sigma = 0 derivatives feed its certificate and its convexity, which the extended "
        "formula combines",
    f"{_ST}.Value":
        "the reward defines the stopping value; its maturity truncation and spot shape lead to "
        "the exercise region and the almost-everywhere horizon value",
    f"{_ST}.Grid":
        "grid sampling comes first; ordered sampling and the sampled rules use it; the finite "
        "exercise grid combines them",
    f"{_ST}.Localization":
        "the Brownian verification is localized, its martingale limits localize to the interior "
        "region, and Ito on the interior leads to the contact martingale and the plane Dynkin "
        "formula",
    f"{_ST}.UsualFiltration":
        "the classical supermartingale is carried to the usual augmentation; the transition law "
        "and the maturity continuity lead to joint continuity of the price",
    f"{_ST}.Canonical":
        "spot decay bounds the canonical price; its positivity gives the strict exercise "
        "geometry, from which the boundary semicontinuity, the contact rule and the continuation "
        "rectangles follow",
    f"{_ST}.Bermudan":
        "the Bermudan convergence statement is reindexed to the grid Bellman equation; the "
        "Brownian Bellman equation gives the delayed and normalised grids and the usual Markov "
        "property, which the waiting argument and the shrinking grids use before the price is "
        "stated in physical units",
    f"{_ST}.Optimality":
        "the discounted supermartingale gives optimality of the contact rule; the stopped "
        "martingale, the rectangle mean value and the test functions follow in turn",
    f"{_ST}.Regularity":
        "the strict drift and the pointwise and pricing tests give the smooth comparison and the "
        "interior regularity; these give the positive exercise boundary, then its continuity, "
        "expiry limit and contact time; smooth fit and the gradient trace give the spatial "
        "regularity and the continuous contract, and the convexity results close the chain",
    f"{_BD}.Problem":
        "the coordinates and the problem come first; the continuous formulation and the "
        "localization barrier use it; the dividend problem builds on the continuous one, and the "
        "delayed price and the exercise geometry on that",
    f"{_BD}.Obstacle":
        "one-sided contact feeds the parabolic tests, which give the obstacle comparison, the "
        "expiry barrier and the near-expiry behaviour",
    f"{_BD}.Comparison":
        "the ODE comparison and the geometric lemmas feed the comparison function, its shape and "
        "tail; the Hopf and maximum arguments give tangency and unimodality, which the assembly "
        "and the conclusion combine before the flat tail",
    f"{_BD}.Speed":
        "the time increment is positive, which makes the boundary strictly monotone in speed and "
        "gives the stock-price conclusion",
}


def file_chain(graph: dict[str, Iterable[str]], folder: str) -> tuple[str, ...]:
    """The folder's chain, derived from the import graph: the folder's module stems ordered by
    longest-path depth, a module importing nothing inside the folder sitting first and every
    other module sitting after the deepest module it imports there (ties by name). Raises
    ValueError when the folder's imports have a cycle."""
    mods = {m for m in graph if m.startswith(folder + ".")}
    inside = {m: [i for i in graph[m] if i in mods] for m in mods}
    stem = {m: m.removeprefix(folder + ".") for m in mods}
    depth: dict[str, int] = {}
    for root in sorted(mods):
        stack, onstack = [(root, False)], set()
        while stack:
            m, done = stack.pop()
            if done:
                depth[m] = 1 + max((depth[i] for i in inside[m]), default=-1)
                onstack.discard(m)
                continue
            if m in depth:
                continue
            if m in onstack:
                raise ValueError(f"{folder}: the imports have a cycle through {stem[m]}")
            onstack.add(m)
            stack.append((m, True))
            stack += [(i, False) for i in inside[m] if i not in depth]
    order = sorted(mods, key=lambda m: (depth[m], stem[m]))
    return tuple(stem[m] for m in order)


def folder_against_order(graph: dict[str, Iterable[str]]) -> list[tuple[str, str]]:
    """The imports `(module, imported)` inside a tower that point to a later folder."""
    out = []
    for root, (order, _) in FOLDER_ORDERS.items():
        def rank(m: str) -> int | None:
            parts = m.removeprefix(root + ".").split(".")
            return order.index(parts[0]) if m.startswith(root + ".") and len(parts) > 1 \
                and parts[0] in order else None
        for m, imps in graph.items():
            a = rank(m)
            if a is not None:
                out += [(m, i) for i in imps if (b := rank(i)) is not None and b > a]
    return sorted(out)


def layer(module: str) -> str | None:
    parts = module.split(".")
    return parts[1] if len(parts) > 2 and parts[0] == "MathFinLib" and parts[1] in LAYERS else None


def allowed(src: str, dst: str) -> bool:
    if src in CORE:
        return dst in CORE and CORE.index(dst) <= CORE.index(src)
    return dst in CORE or dst == src or (src, dst) in EDGES


def against_direction(graph: dict[str, Iterable[str]]) -> list[tuple[str, str]]:
    """The imports `(module, imported)` between two layers that the direction forbids."""
    out = []
    for m, imps in graph.items():
        a = layer(m)
        if a is None:
            continue
        out += [(m, i) for i in imps if (b := layer(i)) is not None and not allowed(a, b)]
    return sorted(out)


def import_graph() -> dict[str, list[str]]:
    return {library.module_name(p): library.library_imports(p.read_text(encoding="utf-8"))
            for p in library.modules()}


def metrics() -> dict[str, int]:
    return {"layer_violations": len(against_direction(import_graph()))}
