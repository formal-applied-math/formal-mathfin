"""A Mermaid identifier must denote exactly one blueprint declaration."""
from types import SimpleNamespace

import pytest

from tools import blueprint_render as br


def test_definition_theorem_and_shared_dependent_have_distinct_edges():
    definition, theorem = "def:snell-envelope", "thm:snell-envelope"
    consumer = "thm:stopping-bound"
    nodes = [
        dict(label=definition, uses=[]),
        dict(label=theorem, uses=[definition]),
        dict(label=consumer, uses=[definition, theorem]),
    ]
    graph = br.render(nodes, [])
    ids = br.graph_ids([n["label"] for n in nodes])
    assert ids[consumer] == "stoppingBound"
    assert ids[definition] != ids[theorem]
    edges = [line.strip() for line in graph.splitlines() if " --> " in line]
    assert sorted(edges) == sorted([
        f"{ids[definition]} --> {ids[theorem]}",
        f"{ids[definition]} --> stoppingBound",
        f"{ids[theorem]} --> stoppingBound",
    ])


def test_frontier_and_punctuation_collisions_share_a_stable_namespace():
    labels = ["def:a-b", "thm:a-b", "thm:a.b", "open:a-b", "thm:a-b-2"]
    ids = br.graph_ids(labels)
    assert ids == br.graph_ids(labels[::-1])
    assert len(set(ids.values())) == len(labels)
    graph = br.render([dict(label=labels[0], uses=[])], [
        SimpleNamespace(label=labels[3], area="other", title="Open", uses=[labels[0]])])
    assert f"{ids[labels[0]]} --> {ids[labels[3]]}" in graph


def test_repeated_label_is_a_data_error():
    with pytest.raises(ValueError, match="Duplicate"):
        br.graph_ids(["thm:old", "thm:old"])
