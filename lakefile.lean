import Lake
open Lake DSL

package MathFinLib where
  -- Mathlib's own syntax-linter set (line length, whitespace, `show` misuse,
  -- headers, unused `Fintype` and `Decidable` instances, …), run at elaboration
  -- so its findings are build warnings. `weak.` because the options are declared
  -- by Mathlib, which loads after the lakefile is read.
  leanOptions := #[
    ⟨`autoImplicit, false⟩,
    ⟨`relaxedAutoImplicit, false⟩,
    ⟨`weak.linter.mathlibStandardSet, true⟩
  ]
  -- Advisory environment-linter gate. `lake lint` runs Batteries' canonical
  -- `runLinter` over the MathFinLib package's declarations — the SAME mechanism
  -- Mathlib uses (`lintDriver := "batteries/runLinter"`), so we consume the
  -- upstream tool rather than re-implement it. The default `@[env_linter]`
  -- suite is the machine check for the values bar's lens-3 (zero slop:
  -- `unusedArguments` = dead hypotheses, `unusedHavesSuffices`, `synTaut`) and
  -- lens-6 (idiomatic register: `simpNF`, `defLemma`, `dupNamespace`).
  -- `lintDriverArgs` scopes the lint to the `MathFinLib` package root
  -- (`getDeclsInPackage MathFinLib`), so Mathlib/BrownianMotion declarations are
  -- not linted. Run on-demand + advisory via `.github/workflows/lint.yml`
  -- (workflow_dispatch): it reports an inventory to triage, it does NOT gate
  -- the per-push build (build.yml stays the enforced soundness floor).
  lintDriver := "batteries/runLinter"
  lintDriverArgs := #["MathFinLib"]

-- Library `MathFinLib` lives at `MathFinLib/*.lean` (default srcDir = ".").
-- `globs := .andSubmodules` builds the umbrella `MathFinLib` *and every*
-- `MathFinLib.*` submodule, not just those reachable from the umbrella's
-- imports. This guarantees `lake build` compiles every file under
-- `MathFinLib/` — including leaf modules nothing imports, such as
-- `MathFinLib.AxiomAudit` (the build-enforced axioms-clean harness). Without it,
-- an unimported file could rot silently.
@[default_target]
lean_lib MathFinLib where
  globs := #[.andSubmodules `MathFinLib]

-- Worked examples and API tests, outside `MathFinLib/` so the library never imports
-- them. Both import only the umbrella `MathFinLib`, as a downstream project does, and
-- are default targets so a plain `lake build` checks them.
@[default_target]
lean_lib MathFinLibExamples where
  globs := #[.andSubmodules `MathFinLibExamples]

@[default_target]
lean_lib MathFinLibTest where
  globs := #[.andSubmodules `MathFinLibTest]

-- Connectors: bridges the library does not prove yet, stated as Lean and closed by `sorry`
-- (docs/specs/2026-11-08-chain-design.md §3.5). Nothing in `MathFinLib/` imports them. A default
-- target, like `Challenge`, so `lake build` checks that every connector still elaborates.
@[default_target]
lean_lib MathFinLibFrontier where
  globs := #[.andSubmodules `MathFinLibFrontier]

-- Palomar registry submission (https://palomar-registry.org). `Challenge.lean`
-- is the small, Mathlib-only statement of record that a mathematical reader is
-- expected to audit; `Solution.lean` repeats those declarations verbatim and
-- discharges them against `MathFinLib/Risk/`. Comparator
-- (leanprover/comparator, driven by `comparator.json`) checks mechanically that
-- the two agree on the statement and that the proof uses only the three
-- permitted axioms.
--
-- `Challenge.lean` deliberately leaves its two theorems as `sorry`: that is the
-- Comparator contract — the Challenge states, the Solution proves — so `lake
-- build` prints a `declaration uses 'sorry'` warning for those two, and ONLY
-- those two. The library itself remains sorry-free (`MathFinLib/AxiomAudit.lean`
-- and `tests/test_values.py` are the enforced floor). Both are default targets
-- so a change that breaks the submission goes red here rather than at intake.
@[default_target]
lean_lib Challenge where
  roots := #[`Challenge]

@[default_target]
lean_lib Solution where
  roots := #[`Solution]

-- The further Palomar entries, one folder each (docs/palomar.md): `Palomar/<Entry>/` holds the
-- Mathlib-only `Challenge`, its `Solution` against the library, the entry's `comparator.json` and
-- its `formalization.yaml`. The ADEH entry above predates the layout and stays at the root.
@[default_target]
lean_lib Palomar where
  globs := #[.submodules `Palomar]

-- The solved open problems, one folder each (docs/research-problems/README.md, "How a solution is
-- recorded"): `Catedra/<ID>/Challenge.lean` is the pinned statement, closed by `sorry`, and
-- `Catedra/<ID>/Solution.lean` proves it from the library. `comparator/<ID>.json` compares the two.
@[default_target]
lean_lib Catedra where
  globs := #[.submodules `Catedra]

-- Lean tooling lives in `MathFinLibTools/`, outside the library: executables that load
-- the built `MathFinLib` environment and report on it. Nothing in `MathFinLib/` imports them,
-- and they are not default targets.
--
-- Blueprint JSON emitter with *inferred* dependency edges (LeanArchitect's
-- own `--json` path omits them; see MathFinLibTools/Blueprint.lean). Used by
-- `tools/blueprint_render.py` to regenerate the docs/blueprint.md spine.
lean_exe blueprint_export where
  root := `MathFinLibTools.Blueprint
  supportInterpreter := true

-- The declaration index: one JSON record per MathFinLib declaration (statement,
-- docstring, proof-term uses, attributes), read by `tools/verify/decl_index.py`
-- and everything built on it (`find`, `decl_diff`, the ratchet's index metrics).
-- See MathFinLibTools/Index.lean and docs/specs/2026-11-05-library-practices-design.md.
lean_exe mathfinlib_index where
  root := `MathFinLibTools.Index
  supportInterpreter := true

-- `lake shake` without its indirect-use over-approximation (see MathFinLibTools/Shake.lean); the
-- import-shake workflow runs it to narrow the library's imports.
lean_exe mathfinlib_shake where
  root := `MathFinLibTools.Shake
  supportInterpreter := true

-- hanwenzhu/LeanArchitect: blueprint extraction directly from Lean source.
-- `@[blueprint]`-annotated (or post-hoc `attribute [blueprint]`-tagged)
-- declarations are exported with auto-inferred dependency edges via the
-- `blueprintJson` lake facet; `docs/blueprint.md`'s graph is GENERATED from
-- that JSON (no hand-maintained DAG). The revision tracks our exact toolchain; its
-- own deps are batteries + Cli only. Declared BEFORE mathlib: Lake gives
-- later requires precedence on transitive conflicts, so mathlib-last keeps
-- batteries/Cli at *Mathlib's* pinned revs (LeanArchitect builds against
-- them; a batteries drift would invalidate the entire baked Mathlib build).
require LeanArchitect from git
  "https://github.com/hanwenzhu/LeanArchitect.git" @
  "4b28c63de73395e13f36f4e4af598964c1d6eeae"

-- Port of RemyDegenne/brownian-motion on the maintainer fork for Lean 4.36.0.
-- Upstream library: Brownian motion construction, multivariate
-- Gaussian, Kolmogorov-Chentsov continuity, Doob's L^p inequality, stochastic
-- integral approximation. Pinned to a specific commit so toolchain bumps stay
-- deterministic. The repo-root lakefile.lean + lake-manifest.json +
-- lean-toolchain are authoritative (mathfinlib.toml just sets local_project = ".").
require BrownianMotion from git
  "https://github.com/raphaelrrcoelho/brownian-motion.git" @
  "5c2a915460b5616089741b52c1d7fe9ed1b37b23"

-- Pin Mathlib to the stable release tested with the BrownianMotion revision above.
-- KEEP LAST: Lake resolves transitive-dependency conflicts in favor of later
-- requires, so mathlib-last pins batteries/Cli/etc. at Mathlib's revs.
require mathlib from git
  "https://github.com/leanprover-community/mathlib4" @
  "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"
