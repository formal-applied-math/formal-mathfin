"""The public application boundary and its use of compiled proofs."""

from dataclasses import replace
from pathlib import Path

import pytest

from tools.verify import downstream as ds
from tools.verify.decl_index import DeclIndex, IndexedDecl
from tools.verify.library import module_path

APP = ds.APPLICATIONS + "Delta"
MARKET = "MathFinLib.Pricing.FTAP"


def decl(name, *uses, module=APP, kind="theorem", private=False, in_type=(), signature=None,
         in_value=None, axioms=()):
    return IndexedDecl(name, kind, module, 0, private, None, "", signature or name,
                       True, uses, (), in_type, uses if in_value is None else in_value, axioms)


def index(*decls):
    return DeclIndex("4", {d.name: d for d in decls})


def test_every_public_client_is_built_and_imports_only_the_umbrella():
    assert ds.source_problems() == []


def test_proof_calls_resolve_local_helpers_and_stop_at_library():
    lib = index(decl("hedge", "internal", module=MARKET), decl("internal", module=MARKET))
    client = index(decl("delta", "helper"), decl("helper", "hedge", "other", private=True),
                   decl("other", "delta", kind="def"))
    used = ds.applications(lib, client)
    assert used == {APP: {"hedge"}}
    assert ds.coverage(lib, used)["market"] == {APP}


def test_no_credit_for_private_or_copied_results_types_definitions_tour_or_api_checks():
    lib = index(decl("copied", module=MARKET), decl("api", module=MARKET),
                decl("input", kind="def", module=MARKET),
                decl("private", private=True, module=MARKET))
    examples = index(decl("main", "api", "private", "input", "helper",
                          in_type=("api",), in_value=("private", "input", "helper")),
                     decl("helper", "api", private=True, in_value=()),
                     decl("copy", "copied", signature="copied"),
                     decl("unused", "api", private=True),
                     decl("tour", "api", module="MathFinLibExamples.Tour"),
                     decl("test", "api", module="MathFinLibTest.Pin"))
    assert ds.applications(lib, examples) == {}


def test_a_constant_in_both_type_and_value_counts():
    lib = index(decl("hedge", module=MARKET))
    client = index(decl("delta", "hedge", in_type=("hedge",)))
    assert ds.applications(lib, client) == {APP: {"hedge"}}


def test_metadata_module_cannot_supply_the_worked_proof():
    lib = index(decl("hedge", module=MARKET))
    client = index(decl("delta", "metadata"), decl("metadata", "hedge", module=ds.PROVENANCE))
    assert ds.applications(lib, client) == {}


def test_stale_or_incompatible_index_is_an_error():
    for missing in ("value_uses", "axioms"):
        stale = replace(decl("delta", "hedge"), **{missing: None})
        with pytest.raises(ValueError, match=missing):
            ds.applications(index(), index(stale))
    with pytest.raises(ValueError, match="toolchain"):
        ds.applications(index(), DeclIndex("3"))
    with pytest.raises(ValueError, match="revision"):
        ds.applications(index(), DeclIndex("4", revision="other"))


def project(root: Path, package=ds.PACKAGE):
    (root / "lakefile.lean").write_text(f"package {package} where\n")
    (root / f"{package}.lean").write_text("module\n")
    app, provenance, pin = (n.replace(ds.PACKAGE, package, 1)
                            for n in (APP, ds.PROVENANCE, "MathFinLibTest.Pin"))
    for module, extra in [(app, "public import " + provenance), (provenance, ""), (pin, "")]:
        f = module_path(module, root)
        f.parent.mkdir(parents=True, exist_ok=True)
        f.write_text(f"module\npublic import {package}\n{extra}\n")
    (root / f"{package}Examples.lean").write_text(
        f"module\npublic import {app}\npublic import {provenance}\n")
    (root / f"{package}Test.lean").write_text(f"module\nimport {pin}\n")


def test_fresh_client_tree_relocates_metadata_without_rewriting_library(tmp_path):
    project(tmp_path)
    out = tmp_path / "stage"
    assert ds.stage(out, tmp_path) == "MathFinLib"
    assert (out / "Downstream.lean").read_text().count("import Downstream.") == 3
    delta = module_path("Downstream." + APP, out).read_text()
    assert "public import Downstream." + ds.PROVENANCE in delta
    assert "public import MathFinLib\n" in delta


@pytest.mark.parametrize("extra", ["import MathFinLib.Pricing.FTAP", "import all MathFinLib",
                                   "public meta import Mathlib", "import MathFinLibTest.Pin",
                                   "public /- comment -/ import\nMathFinLib.Strict"])
def test_direct_access_to_an_internal_module_is_rejected(tmp_path, extra):
    project(tmp_path)
    p = module_path(APP, tmp_path)
    p.write_text(p.read_text() + extra + "\n")
    with pytest.raises(ValueError, match="umbrella"):
        ds.stage(tmp_path / "stage", tmp_path)


def test_packed_header_and_reverse_imports_preserve_boundary(tmp_path):
    project(tmp_path)
    p = module_path(APP, tmp_path)
    p.write_text("module public import Mathlib\n" + p.read_text().removeprefix("module\n"))
    (tmp_path / "MathFinLib.lean").write_text(f"module public import {APP}\n")
    errors = ds.source_problems(tmp_path)
    assert any("umbrella" in e and "Mathlib" in e for e in errors)
    assert any("library imports client" in e and APP in e for e in errors)


@pytest.mark.parametrize("package", ["MathFin", "MathFinLib"])
def test_historical_staging_compiles_every_client_even_if_aggregate_omits_it(tmp_path, package):
    project(tmp_path, package)
    (tmp_path / f"{package}Test.lean").write_text("module\n")
    out = tmp_path / "stage"
    with pytest.raises(ValueError, match="missing"):
        ds.stage(out, tmp_path)
    assert ds.stage(out, tmp_path, historical=True) == package
    assert f"import Downstream.{package}Test.Pin" in (out / "Downstream.lean").read_text()
    staged_app = module_path("Downstream." + APP.replace(ds.PACKAGE, package, 1), out)
    assert f"public import Downstream.{package}Examples.Applications.Provenance" in staged_app.read_text()


def test_current_checkout_always_requires_complete_aggregates(tmp_path):
    project(tmp_path)
    (tmp_path / "MathFinLibTest.lean").write_text("module\n")
    stager = tmp_path / "tools/verify/downstream.py"
    stager.parent.mkdir(parents=True)
    stager.touch()
    with pytest.raises(ValueError, match="missing"):
        ds.stage(tmp_path / "stage", tmp_path, historical=True)


def test_unregistered_client_and_commented_out_import_fail(tmp_path):
    project(tmp_path)
    p = module_path(APP, tmp_path)
    p.write_text("/- public import MathFinLib -/\n")
    (tmp_path / "MathFinLibExamples.lean").write_text(f"-- import {APP}\n")
    errors = ds.source_problems(tmp_path)
    assert any("missing" in e and APP in e for e in errors)
    assert any("umbrella" in e for e in errors)


def test_a_cell_without_use_or_missing_compiled_client_is_reported(tmp_path, monkeypatch):
    project(tmp_path)
    monkeypatch.setattr(ds.taxonomy, "cells", lambda: {"market": {"modules": [MARKET]}})
    lib = index(decl("hedge", module=MARKET))
    assert ds.check(lib, index(decl("delta", "hedge")), tmp_path) == []
    errors = ds.check(lib, index(), tmp_path)
    assert any(e.startswith(APP) for e in errors)
    assert any(e.startswith("market:") for e in errors)


def test_strict_landmark_mode_rejects_missing_file(tmp_path):
    project(tmp_path)
    errors = ds.check(index(), index(), tmp_path, require_landmarks=True)
    assert any("expected at least one headline result" in e for e in errors)


def test_the_headline_result_itself_needs_a_proof_use(tmp_path):
    project(tmp_path)
    (tmp_path / "docs").mkdir()
    (tmp_path / ds.LANDMARKS).write_text(
        '[[landmark]]\ndecl = "bound"\ntitle = "Bound"\nsummary = "Estimate"\nscope = "Finite"\n')
    lib = index(decl("hedge", "bound", module=MARKET), decl("bound", module=MARKET))
    errors = ds.check(lib, index(decl("delta", "hedge")), tmp_path)
    assert any(e.startswith("bound:") for e in errors)
    client = index(decl("one", "bound"), decl("two", "bound"))
    assert [d.name for d in ds.proofs_by_theorem(lib, client)["bound"]] == ["one"]
    assert not any(e.startswith("bound:") for e in ds.check(lib, client, tmp_path))
