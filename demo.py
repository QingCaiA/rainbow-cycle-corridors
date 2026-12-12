"""Small labelled illustrations. No Lean proof depends on this program."""
from itertools import combinations
from collections import Counter


def cycle(*vs):
    assert len(vs) == len(set(vs)) >= 3
    return {tuple(sorted((a, b))) for a, b in zip(vs, (*vs[1:], vs[0]))}


def triple(d, e, r, s):
    """Labels match Corridor.Normal's mid and endAt functions."""
    assert min(d, e) >= 1 and min(d+e, r, s) >= 3
    l, p, m, n = d+e, max(d, e), max(r, s), min(r, s)
    return (cycle(*[(0, i) for i in range(l)]) |
            cycle((0, p), *[(1, i) for i in range(1, m)]) |
            cycle((0, 0), *[(2, i) for i in range(1, n)]))


def neighbors(edges):
    adj = {}
    for a, b in edges:
        adj.setdefault(a, set()).add(b)
        adj.setdefault(b, set()).add(a)
    return adj


def forest(adj, vertices):
    rem = set(vertices)
    while rem:
        low = [v for v in rem if len(adj[v] & rem) <= 1]
        if not low:
            return False
        rem.difference_update(low)
    return True


def screen(adj, chosen):
    return all(len(row & chosen) <= 1 for row in adj.values()) and forest(adj, set(adj)-chosen)


def main():
    for lengths in [(2, 1, 3, 3), (2, 1, 3, 4), (3, 1, 3, 3), (2, 2, 3, 3), (3, 4, 4, 6)]:
        edges = triple(*lengths)
        graph = neighbors(edges)
        assert len(graph)+2 == sum(lengths) == len(edges)
        print("arc lengths, end lengths", lengths, "vertices", len(graph), "edges", len(edges))
        print("  junctions", sorted(v for v in graph if len(graph[v]) == 4))
    edges = {(0, 1), (1, 2)} | cycle(0, 3, 4) | cycle(0, 5, 6) | cycle(2, 7, 8) | cycle(2, 9, 10)
    adj = neighbors(edges)
    hub = {v for v in adj if len(adj[v]) >= 4}
    assert hub == {0, 2} and (0, 2) not in edges
    inside = {0, 1, 2}
    outside = set(adj)-inside
    assert forest(adj, inside) and forest(adj, outside)
    assert all(len(adj[v] & inside) <= 1 for v in outside)
    values = Counter(screen(adj, set(chosen)) for j in range(12)
                     for chosen in combinations(sorted(adj), j))
    assert values == {False: 2048}
    print("bridge edges", sorted(edges))
    print("SplitOne partition", sorted(inside), sorted(outside))
    print("Screen test", sum(values.values()), "subsets examined,", values[True], "accepted")


if __name__ == "__main__":
    main()
