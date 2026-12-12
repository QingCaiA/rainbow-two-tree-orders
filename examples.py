"""Illustrate the proved tests. Pure Python 3.10+, independent of verification."""
from collections import Counter
from itertools import combinations, permutations, product
import argparse
import json
from pathlib import Path


def edge(a, b):
    return (min(a, b), max(a, b))


def graph(n, pairs):
    if type(n) is not int or n < 2:
        raise ValueError("order must be an integer >= 2")
    g = {x: set() for x in range(n)}
    for a, b in pairs:
        if type(a) is not int or type(b) is not int or a not in g or b not in g:
            raise ValueError("vertex outside range(order)")
        if a == b or b in g[a]:
            raise ValueError("loop or duplicate edge")
        g[a].add(b)
        g[b].add(a)
    return g


def at_most_two(g):
    h = {v: ns.copy() for v, ns in g.items()}
    todo = [v for v, ns in h.items() if len(ns) <= 2]
    while todo:
        v = todo.pop()
        for x in h.pop(v):
            h[x].remove(v)
            if len(h[x]) == 2:
                todo.append(x)
    return not h


def test(t):
    """Use only edges of the first four-vertex path as candidates."""
    candidates = None
    count = 0
    for b, nb in t.items():
        for c in nb:
            if b >= c:
                continue
            for a in nb - {c}:
                for d in t[c] - {b, a}:
                    count += 1
                    path = {edge(a, b), (b, c), edge(c, d)}
                    candidates = path if candidates is None else candidates & path
    common = sorted(candidates or [])
    low = [(i, j) for i, j in common if max(len(t[i]), len(t[j])) <= 2]
    return {"paths": count, "common": common, "low": low,
            "order": "k^(4/3)" if count == 0 or low else "k^(5/4)"}


def classify(g):
    n = len(g)
    if sum(map(len, g.values())) != 4*n - 6 or not at_most_two(g):
        return {"order": "outside this test"}
    if n == 2:
        return {"order": "infinity"}
    if n < 5:
        return {"order": "sqrt(k^3/log k)"}
    apex = [v for v in g if len(g[v]) == n-1]
    if not apex:
        return {"order": "k", "apex": []}
    a = apex[0]
    return {"apex": apex, "removed": a,
            **test({v: ns - {a} for v, ns in g.items() if v != a})}


def cone(parents):
    # The tree is on 1,...,n. Its apex is 0.
    n = len(parents) + 1
    return graph(n+1, [(0, v) for v in range(1, n+1)] +
                 [(child, p) for child, p in enumerate(parents, 2)])


def sample():
    for m in (4, 5, 6, 7):
        yield "K1 join P" + str(m), cone(range(1, m))
    yield "two-ended (3,2)", cone([1, 2, 3, 1, 1, 1, 4, 4])
    yield "double star (2,2)", cone([1, 1, 1, 2, 2])
    yield "book with four pages", cone([1, 1, 1, 1])
    yield "P6 squared", graph(6, [(a, b) for a, b in combinations(range(6), 2) if b-a <= 2])
    yield "K4 with one edge subdivided", graph(5, list(combinations(range(4), 2))[1:] +
                                               [(0, 4), (4, 1)])
    yield "three triangles meeting in sequence", graph(7, [(a, b) for s in (0, 2, 4)
                                                           for a, b in combinations(range(s, s+3), 2)])


def independent(t):
    """Try deleting edges and test star components by their degree sequences."""
    edges = {edge(x, y) for x in t for y in t[x]}
    for removed in [None, *sorted(edges)]:
        if removed and any(len(t[v]) > 2 for v in removed):
            continue
        deg = Counter(v for e in edges - {removed} for v in e)
        if all(min(deg[x], deg[y]) <= 1 for x, y in edges - {removed}):
            return "k^(4/3)"
    return "k^(5/4)"


def self_test():
    for n in range(4, 9):
        hist = Counter()
        for parents in product(*(range(1, v) for v in range(2, n+1))):
            g = cone(parents)
            result = classify(g)
            t = {v: g[v] - {0} for v in range(1, n+1)}
            ref = independent(t)
            if ref != result["order"]:
                raise AssertionError((parents, result, ref))
            if n <= 6:
                paths = sum(b in t[a] and c in t[b] and d in t[c]
                            for a, b, c, d in permutations(t, 4))
                if paths != 2 * result["paths"]:
                    raise AssertionError(parents)
            hist[ref] += 1
        print("recursive trees", n, "vertices", sorted(hist.items()))
    expect = ["k^(4/3)"]*3 + ["k^(5/4)", "k^(4/3)", "k^(5/4)", "k^(4/3)",
                                "k", "k", "outside this test"]
    if [classify(g)["order"] for _, g in sample()] != expect:
        raise AssertionError("boundary examples")
    for n in (2, 3, 4):
        expected = "infinity" if n == 2 else "sqrt(k^3/log k)"
        if classify(cone(range(1, n-1)))["order"] != expected:
            raise AssertionError(n)
    print("PASS illustrative checks")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--input", type=Path, help="JSON object with order and edges")
    parser.add_argument("--self-test", action="store_true")
    args = parser.parse_args()
    if args.input:
        data = json.loads(args.input.read_text(encoding="utf-8"))
        print(json.dumps(classify(graph(data["order"], data["edges"]))))
    else:
        for name, g in sample():
            print(name, json.dumps(classify(g)))
    if args.self_test:
        self_test()
