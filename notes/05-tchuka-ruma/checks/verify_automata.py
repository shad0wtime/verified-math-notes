"""Exact all-length certificate for the no-wrap relay variant of Tchuka Ruma.
Python >=3.8; no dependencies. The compact NFA covers k=1,2,3.
Run the separate JS verifier for k=4 (larger intermediate graphs)."""
from collections import deque

def advance(graph, final):
    """Return the new language as a trimmed NFA, and raw reachable count."""
    ids = {(0, 0): 0}
    pairs = [(0, 0)]
    edges = []
    predecessors = [[]]
    accepting = set()
    for i, (q, carry) in enumerate(pairs):
        if q in final and carry == 1:
            accepting.add(i)
        outgoing = set()
        for v, dest in graph[q]:
            if carry == 0:
                options = [(v, 0)]
                if v:
                    options.append((0, v))
            elif carry == 1:
                options = [(0, v + 1)] if v else []
            else:
                options = [(v + 1, carry - 1)]
            for emitted, newcarry in options:
                pair = (dest, newcarry)
                if pair not in ids:
                    ids[pair] = len(pairs)
                    pairs.append(pair)
                    predecessors.append([])
                j = ids[pair]
                outgoing.add((emitted, j))
                predecessors[j].append(i)
        edges.append(sorted(outgoing))
    productive = set(accepting)
    queue = deque(accepting)
    while queue:
        for p in predecessors[queue.popleft()]:
            if p not in productive:
                productive.add(p); queue.append(p)
    if 0 not in productive:
        return [], set(), len(pairs)
    order = sorted(productive)
    relabel = {old: i for i, old in enumerate(order)}
    new_graph = [[(v, relabel[j]) for v, j in edges[i] if j in productive]
                 for i in order]
    return new_graph, {relabel[i] for i in accepting}, len(pairs)

def min_length(graph, final):
    if not graph:
        return None
    queue = deque([(0, 0)])
    seen = {0}
    while queue:
        i, d = queue.popleft()
        if i in final:
            return d
        for _, j in graph[i]:
            if j not in seen:
                seen.add(j); queue.append((j, d + 1))
    raise AssertionError("An accepting path should exist after trimming.")

def physical_witness(k, n, starts):
    """Direct sowing simulator. Pits numbered from the left, starting at 1."""
    pits = [k] * n
    score = 0
    for start in starts:
        i = start - 1
        assert 0 <= i < n and pits[i] > 0
        while True:
            count, pits[i] = pits[i], 0
            assert count > 0 and i + count <= n
            for j in range(i + 1, i + count + 1):
                if j < n:
                    pits[j] += 1
            i += count
            if i == n:
                score += 1
                break
            assert pits[i] >= 2, "Last seed landed in an empty pit."
        assert sum(pits) + score == n * k
    return pits

def equivalent_to_seven_seed_pattern(graph, final):
    """Check the claimed expression by language equivalence, not by sampling.
    DFA reads 1*00(20)*010110100; missing transitions enter a dead state."""
    pat=[{1:0,0:1},{0:2},{2:1,0:3},{1:4},{0:5},{1:6},
         {1:7},{0:8},{1:9},{0:10},{0:11},{}]
    assert all(v in range(4) for row in graph for v,_ in row)
    init=(frozenset([0]),0)
    queue=deque([init]); seen={init}
    while queue:
        S,p=queue.popleft()
        if bool(S & final)!=(p==11):
            return False
        for v in range(4):
            T=frozenset(j for i in S for a,j in graph[i] if a==v)
            state=(T, pat[p].get(v,-1) if p>=0 else -1)
            if state not in seen:
                seen.add(state); queue.append(state)
    return True

WITNESSES = {
    1:(11,[11,1,11,7,11,3,11]),
    2:(20,[19,1,10,19,4,2,19,6,7,19,10,13,16,11,18]),
    3:(24,[22,2,6,1,22,12,7,3,22,5,10,11,22]),
    4:(35,[32,2,7,3,4,32,1,7,13,31,6,10,7,14,20,28,25,15,9,18,26,11,21,26,27,30])
}
for k,(n,w) in WITNESSES.items():
    pits=physical_witness(k,n,w)
    print(f"physical witness k={k}, n={n}: {len(w)} points, {sum(pits)} left.")
for k in (1,2,3):
    n,w=WITNESSES[k]
    graph, final = [[(k,0)]], {0}
    print("k  score  reachable  productive  shortest")
    for r in range(1,len(w)+2):
        graph, final, size=advance(graph,final)
        length=min_length(graph,final)
        print(k,r,size,len(graph),length)
        if r==len(w):
            assert length==n
            if k==1:
                assert equivalent_to_seven_seed_pattern(graph,final)
        elif r==len(w)+1:
            assert not graph
            assert size=={1:31,2:301,3:7194}[k]
print("Verified all three upper bounds, four explicit witnesses, and the exact k=1 pattern.")
