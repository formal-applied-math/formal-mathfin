"""A verified cohort must work together and retain every assigned result."""
import pytest

from tools.replay import integrate, joint, queue, research

B = "public import MathFinLibTest.B"
C = "public import MathFinLibTest.C"
D = "public import MathFinLibTest.D"
ORIGINAL = "module\n\n" + B + "\n" + D + "\n\n/-! public tests -/\n"


def test_public_tests_merge_deterministically():
    edited = ORIGINAL.replace(D, C + "\n" + D)
    assert joint.added_imports(ORIGINAL, edited, {C}) == {C}
    assert joint.merge_imports(ORIGINAL, {C}) == edited
    assert joint.merge_imports(ORIGINAL, set()) == ORIGINAL
    for other in (ORIGINAL, edited.replace(B, ""), edited.replace(C, C + "\n" + C),
                  edited.replace("public tests", "secret"), edited.replace(C, "public import Other")):
        with pytest.raises(ValueError):
            joint.added_imports(ORIGINAL, other, {C})
    with pytest.raises(ValueError):
        joint.added_imports(ORIGINAL, edited, set())
    with pytest.raises(ValueError):
        joint.merge_imports(ORIGINAL.replace(B, B + "\n-- skip"), {C})


def test_cohort_may_not_ignore_a_failed_job(tmp_path, monkeypatch):
    plan = dict(assignments={"a": {}, "b": {}}, base="abc")
    monkeypatch.setattr(queue, "batch_budget", lambda jobs: (plan, 5))
    monkeypatch.setattr(queue, "read_job", lambda root: dict(live=True, contributor="Contributor",
                                                           research={"challenge": True}))
    monkeypatch.setattr(queue, "load", lambda root: dict(phase="exhausted"))
    with pytest.raises(ValueError, match="lacks a complete"):
        joint.reviewed(tmp_path)
    (tmp_path / "batch.json").write_text("{}")
    monkeypatch.setattr(joint, "confirm", lambda root, job: dict(round=1 if root.name == "a" else 3))
    assert joint.reviewed(tmp_path)["first_round"] == 1
    (tmp_path / "STOP").touch()
    with pytest.raises(ValueError, match="active frozen"):
        joint.reviewed(tmp_path)


def test_state_change_during_restart_stops_assembly(tmp_path, monkeypatch):
    records = iter([dict(revision=1), dict(revision=2)])
    monkeypatch.setattr(joint, "reviewed", lambda jobs: next(records))
    monkeypatch.setattr(queue, "drain", lambda jobs, budget, wait: budget)
    jobs = tmp_path / "jobs"
    jobs.mkdir()
    with pytest.raises(ValueError, match="changed the review"):
        joint.qualify(jobs, tmp_path / "combined")
    assert not (tmp_path / "combined").exists()


def test_warn_only_on_added_lines():
    diff = """+++ b/MathFinLib/Proof.lean
@@ -3,0 +4,3 @@
@@ -17 +20 @@
@@ -42 +44,0 @@
"""
    warn = "/app/MathFinLib/Proof.lean:{}:2: warning: too long"
    for n in (3, 7, 21, 44):
        integrate.check_warnings(diff, warn.format(n))
    integrate.check_warnings(diff, warn.format(5).replace("Proof", "Unrelated"))
    for n in (4, 5, 6, 20):
        with pytest.raises(integrate.Rejected, match="too long"):
            integrate.check_warnings(diff, warn.format(n))


@pytest.mark.parametrize("message", ["error: Type mismatch", "error: Application type mismatch",
                                     "error(lean.applicationTypeMismatch): Application type mismatch",
                                     "error: Tactic `apply` failed: could not unify the conclusion"])
def test_diagnose_signature_without_leaking_the_private_use(tmp_path, message):
    log = tmp_path / "checks.log"
    log.write_text(f"checking independent downstream use\n/Consumer.lean:16:3: {message}\n"
                   "secret has type\nbut is expected to have type\nmore secret\n"
                   "verified downstream proof SecretUse using MathFinLib.target\n")
    report = queue.repair_log(log)
    assert "does not imply the full assigned statement" in report and "secret" not in report.lower()
    assert "fully elaborated binder order" in report


def test_a_failed_economic_use_is_reported_as_such(tmp_path):
    log = tmp_path / "checks.log"
    log.write_text("checking independent downstream use\n/Consumer.lean:16:3: error: unsolved goals\nsecret")
    report = queue.repair_log(log)
    assert "downstream use failed" in report and "secret" not in report


def test_scope_is_bound_to_the_verified_scratch_file():
    proof = "theorem MathFinProbe.result : True := trivial"
    digest = research.author.sha(proof.encode())
    log = f'{digest}-fragment\nwarning: trace "{digest}-full"\n'
    assert research.classification(proof, log) == "fragment"
    for other in ("", log + digest + "-full", log + digest + "-fragment"):
        with pytest.raises(ValueError):
            research.classification(proof, other)
    with pytest.raises(ValueError):
        research.classification(proof + " ", log)


def test_taxonomy_follows_only_the_assigned_verified_landmark():
    original = ('[[cell]]\nkey = "pricing"\nlandmarks = [\n  "MathFinLib.old",\n'
                '  "MathFinLib.other",\n]\n# leave this alone\n')
    old = dict(label="thm:price", name="MathFinLib.old", module="MathFinLib.Asset", leanOk=True)
    new = old | dict(name="MathFinLib.new")
    j = dict(labels=[old["label"]], api=[new["name"]], axioms=[new["name"]],
             research=dict(baseline=old["name"], target=new["name"]))
    updated = integrate.landmarks(original, [old], [new], [j])
    assert updated == original.replace('"MathFinLib.old"', '"MathFinLib.new"')
    assert integrate.landmarks(updated, [old], [new], [j]) == updated
    assert integrate.landmarks(original, [old], [new, old | {"label": "thm:kept"}], [j]) == original
    assert integrate.landmarks(original, [old], [new], [{}]) == original
    for change in [dict(module="MathFinLib.Different"), dict(leanOk=False),
                   dict(name="MathFinLib.another"), dict(label="thm:other")]:
        with pytest.raises(integrate.Rejected):
            integrate.landmarks(original, [old], [new | change], [j])
    for change in [dict(api=[]), dict(labels=[]), dict(axioms=[])]:
        with pytest.raises(integrate.Rejected):
            integrate.landmarks(original, [old], [new], [j | change])
    with pytest.raises(integrate.Rejected):
        integrate.landmarks(original.replace(".other", ".new"), [old], [new], [j])
    with pytest.raises(integrate.Rejected):
        integrate.landmarks(original + '# "MathFinLib.old"\n', [old], [new], [j])
    with pytest.raises(integrate.ScopeError):
        integrate.validate(["docs/taxonomy.toml"], ["docs/taxonomy.toml"])
