"""Independent finite strict-precedence oracle for Lean differential fixtures.

Kahn traversal checks cycles; pair-composition checks supplied transitivity.
Rank is an acyclicity witness, never a winner score. Inputs are synthetic.
"""
from itertools import permutations, product


def topological_ranks(ids, edges):
    """Return one certificate or None for a cycle. No preference selection."""
    remaining = set(ids)
    ranks = {}
    while remaining:
        roots = sorted(a for a in remaining if not any(
            h in remaining and l == a for h, l in edges))
        if not roots:
            return None
        for root in roots:
            ranks[root] = len(ranks)
            remaining.remove(root)
    return ranks


def strict_result(ids, edges, rank):
    if len(set(ids)) != len(ids) or len(set(edges)) != len(edges):
        return ("malformed", [])
    if any(h not in ids or l not in ids for h, l in edges):
        return ("malformed", [])
    if topological_ranks(ids, edges) is None:
        return ("cyclic", [])
    relation = set(edges)
    if any(rank.get(h, 0) >= rank.get(l, 0) for h, l in relation):
        return ("malformed", [])
    if any((a, c) not in relation for a, b in relation for bb, c in relation if b == bb):
        return ("malformed", [])
    # Independent oracle: indegree count, not Lean's maximalIds filter/any.
    indegree = dict.fromkeys(ids, 0)
    for _, lower in relation:
        indegree[lower] += 1
    maxima = [a for a in ids if indegree[a] == 0]
    if not maxima:
        return ("empty", [])
    if len(maxima) == 1:
        return ("uniqueMaximal", maxima)
    return ("incomparableMaxima", maxima)


def cases():
    ids = [0, 1, 2]
    pairs = list(product(ids, repeat=2))
    # 512 graphs including loops, fixed carrier order.
    for mask in range(1 << len(pairs)):
        e = [p for i, p in enumerate(pairs) if (mask >> i) & 1]
        r = topological_ranks(ids, e) or {}
        yield ("all_graphs", ids, e, r, strict_result(ids, e, r))
    # All loop-free graphs, all six enumeration orders, separately labelled.
    pairs = [(h, l) for h, l in pairs if h != l]
    for mask in range(1 << len(pairs)):
        e = [p for i, p in enumerate(pairs) if (mask >> i) & 1]
        r = topological_ranks(ids, e) or {}
        for order in permutations(ids):
            order = list(order)
            yield ("permutations", order, e, r, strict_result(order, e, r))
        for subset_mask in range(1 << len(ids)):
            carrier = [a for i, a in enumerate(ids) if (subset_mask >> i) & 1]
            induced = [(h,l) for h,l in e if h in carrier and l in carrier]
            rank = topological_ranks(carrier, induced) or {}
            yield ("induced_subsets", carrier, induced, rank, strict_result(carrier, induced, rank))
    # Controls including bad rank vs actual cycles and incomparable rank values.
    specials = [
        ([0,1], [(0,1)], {0:1,1:0}),
        ([0,1], [], {0:0,1:100}),
        ([0,0], [], {}),
        ([0,1], [(0,1),(0,1)], {0:0,1:1}),
        ([0,1], [(0,2)], {0:0,1:1}),
        ([0,1,2], [(0,1),(1,2)], {0:0,1:1,2:2}),
        ([0,1], [(0,1),(1,0)], {0:0,1:1}),
        ([], [], {}),
    ]
    for carrier, edges, rank in specials:
        yield ("adversarial", carrier, edges, rank, strict_result(carrier, edges, rank))
