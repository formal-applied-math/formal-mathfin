"""Find relevant library lemmas by comparing statements and the proofs of their neighbours."""
from __future__ import annotations

from collections import Counter, defaultdict
from math import log, sqrt
from pathlib import Path
import re

from tools.verify.decl_index import DeclIndex, IndexedDecl


def features(statement: str, objects: tuple[str, ...]) -> frozenset[str]:
    """Use the compiler's object identities and the printed mathematical vocabulary."""
    words = re.findall(r"[\w']+(?:\.[\w']+)*|[∫∑∏∈≤≥≠↔→<>+*/^=-]", statement)
    # Single-letter variables and pretty-printer instance names carry little information.
    terms = {w for w in words if (len(w) > 2 or not w.isidentifier())
             and not re.fullmatch(r"inst(?:_\d+)?|u_\d+|Type|Prop|fun", w)}
    return frozenset(terms.union(objects))


def proof_refs(d: IndexedDecl) -> set[str]:
    names = getattr(d, "type_uses", None)
    # Earlier indices did not distinguish statement references from proof references.
    return set(d.uses).difference(names) if names is not None else set()


class Premises:
    def __init__(self, index: DeclIndex):
        self.public = {d.name: d for d in index.theorems() if not d.private}
        self.words = {}
        self.hits = defaultdict(set)
        for name, d in self.public.items():
            tokens = features(d.type, getattr(d, "type_uses", None) or ())
            self.words[name] = tokens
            for token in tokens:
                self.hits[token].add(name)

    def rank(self, statement: str, objects: tuple[str, ...], allowed: set[str],
             module: str) -> tuple[list[str], list[str], list[str]]:
        """Rank only eligible premises. Never inspect a query proof or its callers."""
        direct: Counter[str] = Counter()
        query = features(statement, objects)
        for token in sorted(query):
            names = self.hits.get(token, set()) & allowed
            if not names:
                continue
            weight = 1 + log((1 + len(allowed)) / (1 + len(names)))
            for name in names:
                direct[name] += weight
        for name in direct:
            direct[name] /= sqrt(len(self.words[name]))
        simple = sorted(direct, key=lambda n: (-direct[n], n))[:8]
        # Keep five close statements. Let supporting lemmas compete for the last three.
        # The module is known from the assignment. Never look at the target's proof.
        scores = {n: score * (1.5 if self.public[n].module == module else 1)
                  for n, score in direct.items()}
        best = sorted(scores, key=lambda n: (-scores[n], n))[:16]
        votes = Counter()
        for name in best:
            deps = proof_refs(self.public[name]) & allowed
            for dep in deps:
                votes[dep] += scores[name] / sqrt(len(deps))
        rest = (set(best) | votes.keys()) - set(best[:5])
        ranked = sorted(rest, key=lambda n: (-scores.get(n, 0) - 0.5 * votes[n], n))
        return simple, best[:8], (best[:5] + ranked)[:8]


def suggestions(index: Path, baseline: str) -> str:
    library = Premises(DeclIndex.load(index))
    d = library.public.get(baseline)
    if not d:
        return ""
    broad, _, hits = library.rank(d.type, d.type_uses or (), set(library.public) - {baseline},
                                  d.module)
    if not hits:
        return ""

    def locations(names):
        return "\n".join(f"{n} ({library.public[n].path}:{library.public[n].line})"
                         for n in names)

    text = ("\nSearch leads from the existing theorem's statement and nearby proofs. "
            "Check the actual hypotheses and try the useful ones in Lean.\n" + locations(hits))
    others = [n for n in broad if n not in hits]
    if others:
        text += "\nAdditional matches without a preference for local results\n" + locations(others)
    return text
