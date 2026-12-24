"""Exercise the actual index exporter against declarations loaded from olean files."""

import os
import shlex
import shutil
import subprocess
from pathlib import Path

import pytest

from tools.verify import downstream as ds
from tools.verify.decl_index import DeclIndex

FIXTURES = Path(__file__).parent / "fixtures" / "downstream"
INDEX_COMMAND = os.environ.get("MATHFINLIB_TEST_INDEX_COMMAND")


@pytest.mark.skipif(not INDEX_COMMAND, reason="compiled index test runs after the Lean build")
def test_compiled_proof_edges_and_axiom_dependencies(tmp_path):
    shutil.copytree(FIXTURES, tmp_path, dirs_exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(tmp_path), env.get("LEAN_PATH")]))
    env["MATHFINLIB_INDEX_REVISION"] = "compiled-fixture"

    def run(*args):
        result = subprocess.run(args, cwd=tmp_path, env=env, capture_output=True, text=True)
        assert result.returncode == 0, result.stdout + result.stderr

    def compile_lean(path):
        run("lean", "-j1", "-DautoImplicit=false", "-DrelaxedAutoImplicit=false",
            "-o", path.replace(".lean", ".olean"), path)

    def export(root):
        out = tmp_path / (root + ".json")
        run(*shlex.split(INDEX_COMMAND), str(out), "1", root)
        return DeclIndex.load(out)

    aggregate = "MathFinLibExamples.lean"
    compile_lean("MathFinLib.lean")
    compile_lean("MathFinLibExamples/Applications/Proofs.lean")
    compile_lean(aggregate)
    lib = export("MathFinLib")
    examples = export("MathFinLibExamples")
    assert lib.revision == examples.revision == "compiled-fixture"

    def claim(name):
        return examples.decls["ClientFixture." + name]

    source, mark = "LibraryFixture.source", "LibraryFixture.mark"
    assert lib.decls[source].uses == ("LibraryFixture.internal",)
    assert lib.decls[source].value_uses is None
    assert claim("copy").type_hash == lib.decls[source].type_hash
    assert any(name.endswith(".helper") for name in claim("throughHelper").value_uses)
    assert source in claim("throughAuxiliary").value_uses
    assert mark in claim("domainOnly").type_uses
    assert mark in claim("typeArgumentOnly").uses
    for name in ("domainOnly", "typeArgumentOnly", "auxiliaryTypeOnly", "bindingForTypeOnly"):
        assert mark not in claim(name).value_uses
    assert source not in claim("unusedBinding").value_uses
    assert mark in claim("typeAndValue").type_uses
    assert mark in claim("typeAndValue").value_uses
    assert "Classical.choice" in claim("withStandardAxiom").axioms
    assert {name: [decl.name for decl in proofs]
            for name, proofs in ds.proofs_by_theorem(lib, examples).items()} == {
        source: ["ClientFixture.throughHelper"],
        mark: ["ClientFixture.typeAndValue"],
    }

    # Recompile the client umbrella with an application that has real calls and unsafe dependencies.
    compile_lean("MathFinLibExamples/Applications/Rejected.lean")
    with (tmp_path / aggregate).open("a", encoding="utf-8") as f:
        f.write("\npublic import MathFinLibExamples.Applications.Rejected\n")
    compile_lean(aggregate)
    examples = export("MathFinLibExamples")
    assert "sorryAx" in claim("partialProof").axioms
    assert any(n.endswith(".localAssumption") for n in claim("throughLocalAxiom").axioms)
    assert "LibraryFixture.untrusted" in claim("throughLibraryAxiom").axioms
    with pytest.raises(ValueError, match="partialProof.*unpermitted axioms.*sorryAx") as error:
        ds.proofs_by_theorem(lib, examples)
    assert "throughLocalAxiom: unpermitted axioms" in str(error.value)
    assert "throughLibraryAxiom: unpermitted axioms" in str(error.value)
