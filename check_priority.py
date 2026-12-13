"""Priority graph structural preflight. A passing graph conveys no juristic authority."""
from collections import deque

def preflight_priority(candidate_ids: list[str], edges: list[dict]) -> None:
    if (not isinstance(candidate_ids, list) or
        any(not isinstance(c, str) or not c.strip() for c in candidate_ids) or
        len(candidate_ids) != len(set(candidate_ids))):
        raise ValueError("invalid or duplicate candidate id")
    if not isinstance(edges, list):
        raise ValueError("invalid priority edges")
    adjacency = {c: [] for c in candidate_ids}
    indegree = {c: 0 for c in candidate_ids}
    seen = set()
    for edge in edges:
        if not isinstance(edge, dict) or set(edge) != {"higher", "lower", "witness"}:
            raise ValueError("invalid edge fields")
        if any(not isinstance(v, str) or not v.strip() for v in edge.values()):
            raise ValueError("invalid edge value")
        h, l = edge["higher"], edge["lower"]
        if h not in adjacency or l not in adjacency or h == l:
            raise ValueError("invalid priority endpoints")
        if (h, l) in seen:
            raise ValueError("duplicate priority edge")
        seen.add((h, l))
        adjacency[h].append(l)
        indegree[l] += 1
    queue = deque(c for c in candidate_ids if indegree[c] == 0)
    visited = 0
    while queue:
        c = queue.popleft()
        visited += 1
        for lower in adjacency[c]:
            indegree[lower] -= 1
            if indegree[lower] == 0:
                queue.append(lower)
    if visited != len(candidate_ids):
        raise ValueError("cyclic priority graph")
