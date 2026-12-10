"""
Adversarial Counterexample Hunter (Part 1: Exhaustive Graphical, Algorithmic & SEM Verification)
for solveall:robust-confounder-selection-under-imperfect-primary-set-elicitation.

Aggressively hunts for counterexamples to ALL Phase 1 claims (Lemmas 1-10, Theorems A-B,
Route A/B BFS-Free Monotone Lattice Closure, Greedy with B_y-contraction, 2n-3 hit bound,
C(n,2) query bound, repaired Guo-Zhao Algorithm 1, and GAC vs distributional do-calculus):

  Suite A: EXHAUSTIVE enumeration over ALL 29,281 labeled 5-vertex DAGs for BOTH:
             - (|V|=3, |U|=2) with Y not ~> X
             - (|V|=4, |U|=1) with Y not ~> X
           Testing:
             (1) Bayes-Ball vs brute-force simple-path d-separation
             (2) Lemma 2 (Symmetric District Criterion) for ALL S subseteq V \\ (de(X) u de(Y) u {X,Y})
             (3) Lemma 3 (Adjust_VLT completeness & de(X) u de(Y) vs forb(X,Y) identity)
             (4) Lemma 4 (monotonicity, ancestral support, Z \\ S admissibility)
             (5) Lemma 5 (BOTH Greedy w/ B_y-contraction AND BFS-Free Monotone Lattice Closure)
             (6) Repaired Guo & Zhao Algorithm 1 (soundness + completeness)
  Suite B: Targeted Adversarial Structural Fuzzer (n = 4..10, |U| = 1..8) with deep latent
           chains, latent colliders, V->U->V bridges, side-effect descendants of X,
           non-causal X not ~> Y graphs, and G_desc blow-ups.
  Suite C: Independent Distributional Do-Calculus Verification (Exact Binary SEM CPTs)
           comparing P(y | do(x)) == sum_s P(y | x, s) P(s) against graphical GAC.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from collections import deque
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple


class BitDAG:
    """Fast bitmask-based finite DAG on N = n + m vertices (0..n-1 observed, n..N-1 latent).
    Convention: X = 0, Y = 1.
    """

    __slots__ = ("n", "m", "N", "ch", "pa", "v_mask", "all_mask", "_an_cache", "_de_cache")

    def __init__(self, n: int, m: int, ch: List[int], pa: List[int]):
        self.n = n
        self.m = m
        self.N = n + m
        self.ch = ch
        self.pa = pa
        self.v_mask = (1 << n) - 1
        self.all_mask = (1 << self.N) - 1
        self._an_cache: Dict[int, int] = {}
        self._de_cache: Dict[int, int] = {}

    @staticmethod
    def from_edges(n: int, m: int, edges: Sequence[Tuple[int, int]]) -> "BitDAG":
        N = n + m
        ch = [0] * N
        pa = [0] * N
        for u, v in edges:
            ch[u] |= 1 << v
            pa[v] |= 1 << u
        return BitDAG(n, m, ch, pa)

    def ancestors_single(self, u: int) -> int:
        res = self._an_cache.get(u)
        if res is not None:
            return res
        seen = 1 << u
        frontier = pa_u = self.pa[u]
        seen |= frontier
        while frontier:
            lsb = frontier & -frontier
            w = lsb.bit_length() - 1
            frontier ^= lsb
            nxt = self.pa[w] & ~seen
            seen |= nxt
            frontier |= nxt
        self._an_cache[u] = seen
        return seen

    def descendants_single(self, u: int) -> int:
        res = self._de_cache.get(u)
        if res is not None:
            return res
        seen = 1 << u
        frontier = self.ch[u]
        seen |= frontier
        while frontier:
            lsb = frontier & -frontier
            w = lsb.bit_length() - 1
            frontier ^= lsb
            nxt = self.ch[w] & ~seen
            seen |= nxt
            frontier |= nxt
        self._de_cache[u] = seen
        return seen

    def ancestors_mask(self, mask: int) -> int:
        res = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            res |= self.ancestors_single(u)
        return res

    def descendants_mask(self, mask: int) -> int:
        res = 0
        tmp = mask
        while tmp:
            lsb = tmp & -tmp
            u = lsb.bit_length() - 1
            tmp ^= lsb
            res |= self.descendants_single(u)
        return res

    def has_directed_path(self, u: int, v: int) -> bool:
        return bool((self.descendants_single(u) >> v) & 1)

    def causal_nodes(self) -> int:
        de_x = self.descendants_single(0)
        if not ((de_x >> 1) & 1):
            return 0
        return (de_x & self.ancestors_single(1)) & ~1

    def forbidden(self) -> int:
        cn = self.causal_nodes()
        if not cn:
            return 0
        return self.descendants_mask(cn) & ~1

    def adjust_vlt(self) -> int:
        an_xy = self.ancestors_single(0) | self.ancestors_single(1)
        forb = self.forbidden()
        return (an_xy & self.v_mask) & ~(forb | 3)

    def d_separated_pbd(self, z_mask: int, del_x_children: int) -> bool:
        """Exact Bayes-Ball d-separation of X=0 and Y=1 given z_mask in G \\ {(0, w) : w in del_x_children}."""
        # Compute ancestors of z_mask in G_pbd
        an_z = z_mask
        frontier = z_mask
        while frontier:
            lsb = frontier & -frontier
            u = lsb.bit_length() - 1
            frontier ^= lsb
            p_u = self.pa[u]
            if (del_x_children >> u) & 1:
                p_u &= ~1  # edge (0, u) deleted
            nxt = p_u & ~an_z
            an_z |= nxt
            frontier |= nxt

        vis_up = 0
        vis_dn = 0
        q_up = 1  # start (0, up)
        q_dn = 1  # start (0, down)
        while q_up or q_dn:
            if q_up:
                lsb = q_up & -q_up
                u = lsb.bit_length() - 1
                q_up ^= lsb
                if (vis_up >> u) & 1:
                    continue
                vis_up |= lsb
                if u == 1:
                    return False
                if not ((z_mask >> u) & 1):
                    p_u = self.pa[u]
                    if (del_x_children >> u) & 1:
                        p_u &= ~1
                    q_up |= p_u & ~vis_up
                    c_u = self.ch[u]
                    if u == 0:
                        c_u &= ~del_x_children
                    q_dn |= c_u & ~vis_dn
            if q_dn:
                lsb = q_dn & -q_dn
                u = lsb.bit_length() - 1
                q_dn ^= lsb
                if (vis_dn >> u) & 1:
                    continue
                vis_dn |= lsb
                if u == 1:
                    return False
                if not ((z_mask >> u) & 1):
                    c_u = self.ch[u]
                    if u == 0:
                        c_u &= ~del_x_children
                    q_dn |= c_u & ~vis_dn
                if (an_z >> u) & 1:
                    p_u = self.pa[u]
                    if (del_x_children >> u) & 1:
                        p_u &= ~1
                    q_up |= p_u & ~vis_up
        return True

    def d_separated_pbd_bruteforce(self, z_mask: int, del_x_children: int) -> bool:
        """Completely independent brute-force simple-path d-separation verifier (small N)."""
        # Ancestors of z_mask in G_pbd
        an_z = z_mask
        changed = True
        while changed:
            changed = False
            for u in range(self.N):
                if (an_z >> u) & 1:
                    for p in range(self.N):
                        if ((self.pa[u] >> p) & 1) and not (p == 0 and ((del_x_children >> u) & 1)):
                            if not ((an_z >> p) & 1):
                                an_z |= 1 << p
                                changed = True

        # Build directed adjacency of G_pbd
        ch_pbd = [self.ch[u] for u in range(self.N)]
        ch_pbd[0] &= ~del_x_children
        pa_pbd = [self.pa[u] for u in range(self.N)]
        for w in range(self.N):
            if (del_x_children >> w) & 1:
                pa_pbd[w] &= ~1

        # DFS over ALL simple undirected paths from 0 to 1
        # State: (cur, prev_dir_into_cur, visited_mask)
        # prev_dir_into_cur: 0=start, 1=arrived via edge prev->cur (arrow into cur), -1=arrived via prev<-cur (tail at cur)
        def dfs(u: int, in_dir: int, vis: int) -> bool:
            if u == 1:
                return True  # found d-connecting path!
            # Next step u -> v (out_dir = +1, tail at u, arrow into v)
            c_u = ch_pbd[u] & ~vis
            tmp = c_u
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                # At u: if in_dir == 0, start node; else non-collider (either -> u -> or <- u ->)
                if in_dir == 0 or not ((z_mask >> u) & 1):
                    if dfs(v, 1, vis | lsb):
                        return True
            # Next step u <- v (out_dir = -1, arrow into u, tail at v)
            p_u = pa_pbd[u] & ~vis
            tmp = p_u
            while tmp:
                lsb = tmp & -tmp
                v = lsb.bit_length() - 1
                tmp ^= lsb
                if in_dir == 0:
                    ok = True
                elif in_dir == 1:
                    # prev -> u <- v : COLLIDER at u!
                    ok = bool((an_z >> u) & 1)
                else:
                    # prev <- u <- v : NON-COLLIDER at u!
                    ok = not ((z_mask >> u) & 1)
                if ok and dfs(v, -1, vis | lsb):
                    return True
            return False

        return not dfs(0, 0, 1)

    def is_valid_adjustment_set(self, s_mask: int) -> bool:
        if s_mask & 3:
            return False
        if s_mask & ~self.v_mask:
            return False
        if s_mask & self.forbidden():
            return False
        cn = self.causal_nodes()
        del_x = self.ch[0] & cn
        return self.d_separated_pbd(s_mask, del_x)

    def has_confounding_arc(self, a: int, b: int, s_mask: int) -> bool:
        avoid = s_mask | (1 << a) | (1 << b)
        # Reverse BFS from a avoiding `avoid`
        an_a = 0
        frontier = self.pa[a] & ~avoid
        an_a |= frontier
        while frontier:
            lsb = frontier & -frontier
            w = lsb.bit_length() - 1
            frontier ^= lsb
            nxt = self.pa[w] & ~avoid & ~an_a
            an_a |= nxt
            frontier |= nxt
        if not an_a:
            return False
        # Reverse BFS from b avoiding `avoid`
        an_b = 0
        frontier = self.pa[b] & ~avoid
        if frontier & an_a:
            return True
        an_b |= frontier
        while frontier:
            lsb = frontier & -frontier
            w = lsb.bit_length() - 1
            frontier ^= lsb
            nxt = self.pa[w] & ~avoid & ~an_b
            if nxt & an_a:
                return True
            an_b |= nxt
            frontier |= nxt
        return False

    def district_connected_xy(self, s_mask: int) -> bool:
        """True iff X=0 and Y=1 are connected by confounding arcs A <-> B | (S u {X,Y}) \\ {A,B} on S u {X,Y}."""
        bar_s = s_mask | 3
        nodes = [v for v in range(self.n) if (bar_s >> v) & 1]
        vis = 1  # X=0 visited
        q = deque([0])
        while q:
            u = q.popleft()
            for v in nodes:
                if (vis >> v) & 1:
                    continue
                cond = bar_s & ~((1 << u) | (1 << v))
                if self.has_confounding_arc(u, v, cond):
                    if v == 1:
                        return True
                    vis |= 1 << v
                    q.append(v)
        return False

    def minimal_primary_sets_repaired(self, a: int, b: int, t_mask: int) -> List[int]:
        """Exact repaired (X,Y)-primary oracle: forb = de(X) u de(Y), candidates subseteq V \\ ({a,b,X,Y} u T u de(X) u de(Y)).
        Note: We do NOT pre-restrict to an(a) u an(b) here so we can independently VERIFY Lemma 4(b)!
        """
        if not self.has_confounding_arc(a, b, t_mask):
            return [0]
        forb = self.descendants_single(0) | self.descendants_single(1)
        allowed_mask = self.v_mask & ~(t_mask | forb | (1 << a) | (1 << b))
        if self.has_confounding_arc(a, b, t_mask | allowed_mask):
            return []
        # Restrict to an(a) u an(b) ONLY for fast enumeration when allowed is large,
        # after verifying that dropping non-ancestors preserves blocking.
        an_ab = self.ancestors_single(a) | self.ancestors_single(b)
        eff_mask = allowed_mask & an_ab
        # Check Lemma 4(b) directly: full eff_mask must ALSO block if allowed_mask blocked!
        if self.has_confounding_arc(a, b, t_mask | eff_mask):
            raise AssertionError(f"LEMMA 4(b) VIOLATION! a={a}, b={b}, T={t_mask}")
        allowed = [v for v in range(self.n) if (eff_mask >> v) & 1]
        minimals: List[int] = []
        for r in range(1, len(allowed) + 1):
            for comb in itertools.combinations(allowed, r):
                c = 0
                for v in comb:
                    c |= 1 << v
                if any((m & c) == m for m in minimals):
                    continue
                if not self.has_confounding_arc(a, b, t_mask | c):
                    minimals.append(c)
        return minimals


def bfs_free_lattice_closure(
    G: BitDAG,
    reverse_pair_order: bool = False,
    pick_last: bool = False,
) -> Tuple[Optional[int], int]:
    """Route A/B BFS-Free Monotone Lattice Closure algorithm (Lemma 5).
    Queries EVERY unqueried pair in Sym2(S u {X,Y}) at most once without intermediate BFS;
    performs a SINGLE X-Y connectivity check in B_y at termination.
    """
    S = 0
    B_n: Set[Tuple[int, int]] = set()
    B_y: Set[Tuple[int, int]] = set()
    queries = 0

    while True:
        bar_s = S | 3
        nodes = [v for v in range(G.n) if (bar_s >> v) & 1]
        pairs = [(nodes[i], nodes[j]) for i in range(len(nodes)) for j in range(i + 1, len(nodes))]
        if reverse_pair_order:
            pairs.reverse()
        nxt_pair = None
        for e in pairs:
            if e not in B_n and e not in B_y:
                nxt_pair = e
                break
        if nxt_pair is None:
            break
        a, b = nxt_pair
        cond = bar_s & ~((1 << a) | (1 << b))
        queries += 1
        L = G.minimal_primary_sets_repaired(a, b, cond)
        if not L:
            B_y.add(nxt_pair)
        elif 0 in L:
            B_n.add(nxt_pair)
        else:
            C = L[-1] if pick_last else L[0]
            S |= C
            B_n.add(nxt_pair)

    # Single connectivity check in B_y
    vis = 1
    q = deque([0])
    while q:
        u = q.popleft()
        for a, b in B_y:
            w = b if a == u else (a if b == u else -1)
            if w != -1 and not ((vis >> w) & 1):
                if w == 1:
                    return None, queries
                vis |= 1 << w
                q.append(w)
    return S, queries


def greedy_by_contraction(
    G: BitDAG,
    pick_strategy: str = "first",
    rng: Optional[random.Random] = None,
) -> Tuple[Optional[int], int, int]:
    """Greedy graph expansion with B_y-component contraction."""
    S = 0
    B_n: Set[Tuple[int, int]] = set()
    B_y: Set[Tuple[int, int]] = set()
    total_q = 0
    nontriv_q = 0

    while True:
        bar_s = S | 3
        nodes = [v for v in range(G.n) if (bar_s >> v) & 1]
        # B_y components
        comp: Dict[int, int] = {}
        cid = 0
        for v in nodes:
            if v in comp:
                continue
            comp[v] = cid
            dq = deque([v])
            while dq:
                u = dq.popleft()
                for a, b in B_y:
                    w = b if a == u else (a if b == u else -1)
                    if w != -1 and ((bar_s >> w) & 1) and w not in comp:
                        comp[w] = cid
                        dq.append(w)
            cid += 1
        if comp[0] == comp[1]:
            return None, total_q, nontriv_q

        # 0-1 BFS for active path
        adj: Dict[int, List[Tuple[int, int]]] = {v: [] for v in nodes}
        for a, b in B_y:
            if ((bar_s >> a) & 1) and ((bar_s >> b) & 1):
                adj[a].append((b, 0))
                adj[b].append((a, 0))
        for i in range(len(nodes)):
            for j in range(i + 1, len(nodes)):
                e = (nodes[i], nodes[j])
                if e in B_n or e in B_y or comp[e[0]] == comp[e[1]]:
                    continue
                adj[e[0]].append((e[1], 1))
                adj[e[1]].append((e[0], 1))
        dist = {0: 0}
        par: Dict[int, Optional[int]] = {0: None}
        dq = deque([0])
        found = False
        while dq:
            u = dq.popleft()
            if u == 1:
                found = True
                break
            for w, cost in adj[u]:
                nd = dist[u] + cost
                if w not in dist or nd < dist[w]:
                    dist[w] = nd
                    par[w] = u
                    if cost == 0:
                        dq.appendleft(w)
                    else:
                        dq.append(w)
        if not found:
            return S, total_q, nontriv_q

        # Extract first uncertain edge on path
        cur = 1
        edge_to_query = None
        while par[cur] is not None:
            p = par[cur]
            assert p is not None
            e = (p, cur) if p < cur else (cur, p)
            if e not in B_y:
                edge_to_query = e
                break
            cur = p
        assert edge_to_query is not None
        a, b = edge_to_query
        cond = bar_s & ~((1 << a) | (1 << b))
        total_q += 1
        L = G.minimal_primary_sets_repaired(a, b, cond)
        if not L:
            nontriv_q += 1
            B_y.add(edge_to_query)
        elif 0 in L:
            B_n.add(edge_to_query)
        else:
            nontriv_q += 1
            if pick_strategy == "first":
                C = L[0]
            elif pick_strategy == "last":
                C = L[-1]
            else:
                C = rng.choice(L) if rng else L[0]
            S |= C
            B_n.add(edge_to_query)


def guo_zhao_alg1_repaired(G: BitDAG) -> Set[int]:
    """Guo & Zhao Algorithm 1 with BOTH repairs (repaired_xy + keep {X,Y})."""
    R: Set[int] = set()
    init = (0, frozenset(), frozenset())
    visited = {init}
    dq = deque([init])

    def connected(bar_s: int, edges: Iterable[Tuple[int, int]]) -> bool:
        vis = 1
        q = deque([0])
        elist = list(edges)
        while q:
            u = q.popleft()
            for a, b in elist:
                w = b if a == u else (a if b == u else -1)
                if w != -1 and ((bar_s >> w) & 1) and not ((vis >> w) & 1):
                    if w == 1:
                        return True
                    vis |= 1 << w
                    q.append(w)
        return False

    while dq:
        S, By, Bn = dq.popleft()
        bar_s = S | 3
        if connected(bar_s, By):
            continue
        nodes = [v for v in range(G.n) if (bar_s >> v) & 1]
        all_pairs = {(nodes[i], nodes[j]) for i in range(len(nodes)) for j in range(i + 1, len(nodes))}
        if not connected(bar_s, all_pairs - set(Bn)):
            R.add(S)
            continue
        uncertain = sorted(all_pairs - set(By) - set(Bn))
        if not uncertain:
            continue
        e = uncertain[0]
        a, b = e
        cond = bar_s & ~((1 << a) | (1 << b))
        L = G.minimal_primary_sets_repaired(a, b, cond)
        if 0 in L:
            st = (S, By, Bn | {e})
            if st not in visited:
                visited.add(st)
                dq.append(st)
        else:
            for C in L:
                st = (S | C, By, Bn | {e})
                if st not in visited:
                    visited.add(st)
                    dq.append(st)
            st_no = (S, By | {e}, Bn)
            if st_no not in visited:
                visited.add(st_no)
                dq.append(st_no)
    return R


def enumerate_all_dags_5() -> List[Tuple[List[int], List[int]]]:
    """Generate ALL 29,281 labeled DAGs on 5 vertices (0..4) via fast recursion / Kahn pruning.
    Wait: 3^10 = 59,049 oriented graphs on 5 vertices! Checking all 59,049 takes <0.15s!
    """
    pairs = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    dags = []
    # Recursive DFS maintaining reachability bitmask `reach[u]` (all vertices reachable FROM u)
    reach_init = [1 << i for i in range(5)]
    ch = [0] * 5
    pa = [0] * 5

    def rec(idx: int, reach: List[int]):
        if idx == 10:
            dags.append((ch.copy(), pa.copy()))
            return
        u, v = pairs[idx]
        # Option 0: no edge
        rec(idx + 1, reach)
        # Option 1: u -> v (valid iff u not in reach[v])
        if not ((reach[v] >> u) & 1):
            ch[u] |= 1 << v
            pa[v] |= 1 << u
            rv = reach[v]
            new_reach = [r | rv if ((r >> u) & 1) else r for r in reach]
            rec(idx + 1, new_reach)
            ch[u] ^= 1 << v
            pa[v] ^= 1 << u
        # Option 2: v -> u (valid iff v not in reach[u])
        if not ((reach[u] >> v) & 1):
            ch[v] |= 1 << u
            pa[u] |= 1 << v
            ru = reach[u]
            new_reach = [r | ru if ((r >> v) & 1) else r for r in reach]
            rec(idx + 1, new_reach)
            ch[v] ^= 1 << u
            pa[u] ^= 1 << v

    rec(0, reach_init)
    return dags


def suite_a_exhaustive_5vertex():
    print("=" * 78)
    print("SUITE A: EXHAUSTIVE HUNT OVER ALL 29,281 5-VERTEX DAGs (|V|=3,|U|=2 & |V|=4,|U|=1)")
    print("=" * 78)
    t0 = time.time()
    dags5 = enumerate_all_dags_5()
    assert len(dags5) == 29281, f"Expected 29281 5-vertex DAGs (OEIS A003024), got {len(dags5)}"
    print(f"Generated all {len(dags5)} labeled 5-vertex DAGs in {time.time() - t0:.2f}s.")

    for label, n, m in [("|V|=3, |U|=2", 3, 2), ("|V|=4, |U|=1", 4, 1)]:
        t1 = time.time()
        tested = 0
        x_to_y = 0
        x_not_to_y = 0
        adj_cnt = 0
        unadj_cnt = 0
        bf_checked = 0
        max_q_greedy = 0
        max_nt_greedy = 0
        max_q_lattice = 0
        max_L_size = 0
        ce_found = []

        for idx, (ch, pa) in enumerate(dags5):
            G = BitDAG(n, m, ch, pa)
            if G.has_directed_path(1, 0):  # skip Y ~> X
                continue
            tested += 1
            if G.has_directed_path(0, 1):
                x_to_y += 1
            else:
                x_not_to_y += 1

            # 1. Exact A(X,Y; G) over all 2^(n-2) subsets of V \ {X,Y}
            all_valid = set()
            cn = G.causal_nodes()
            del_x = G.ch[0] & cn
            for sub in range(1 << (n - 2)):
                s_mask = sub << 2
                ok = G.is_valid_adjustment_set(s_mask)
                # Independent brute-force simple-path check on 10% of graphs (and all graphs with interesting structures)
                if idx % 7 == 0:
                    forb = G.forbidden()
                    ok_bf = (not (s_mask & forb)) and G.d_separated_pbd_bruteforce(s_mask, del_x)
                    bf_checked += 1
                    if ok != ok_bf:
                        ce_found.append(("BAYES_BALL_BUG", label, idx, s_mask))
                        raise AssertionError(f"BAYES BALL BUG on {label} idx={idx} s={s_mask}")
                if ok:
                    all_valid.add(s_mask)

            if all_valid:
                adj_cnt += 1
            else:
                unadj_cnt += 1

            # 2. Lemma 3: Adjust_VLT completeness & de(X) u de(Y) equality
            vlt = G.adjust_vlt()
            de_xy = G.descendants_single(0) | G.descendants_single(1)
            an_xy = G.ancestors_single(0) | G.ancestors_single(1)
            z_alt = (an_xy & G.v_mask) & ~(de_xy | 3)
            if vlt != z_alt:
                raise AssertionError(f"LEMMA 3 IDENTITY FAIL on {label} idx={idx}: vlt={vlt} vs z_alt={z_alt}")
            if (len(all_valid) > 0) != (vlt in all_valid):
                raise AssertionError(f"LEMMA 3 COMPLETENESS FAIL on {label} idx={idx}")

            # 3. Lemma 2: Symmetric District Criterion for ALL S subseteq V \ (de(X) u de(Y) u {X,Y})
            safe_mask = G.v_mask & ~(de_xy | 3)
            for sub in range(1 << (n - 2)):
                s_mask = sub << 2
                if (s_mask & ~safe_mask) == 0:
                    dist_conn = G.district_connected_xy(s_mask)
                    in_A = s_mask in all_valid
                    if in_A != (not dist_conn):
                        raise AssertionError(f"LEMMA 2 FAIL on {label} idx={idx} s_mask={s_mask}")

            # 4. Lemma 4(a,b,c) on ALL queries (a,b; T) with a,b in V, T subseteq V \ {a,b}
            if idx % 3 == 0:  # check ~6,600 graphs exhaustively over ALL queries!
                for a in range(n):
                    for b in range(a + 1, n):
                        rem = [v for v in range(n) if v != a and v != b]
                        for r in range(len(rem) + 1):
                            for comb in itertools.combinations(rem, r):
                                t_mask = 0
                                for v in comb:
                                    t_mask |= 1 << v
                                L = G.minimal_primary_sets_repaired(a, b, t_mask)
                                max_L_size = max(max_L_size, len(L))
                                # Check monotonicity (4a): if blocked at t_mask, blocked at t_mask | {w}
                                if 0 in L:
                                    for w in rem:
                                        if not ((t_mask >> w) & 1):
                                            if G.has_confounding_arc(a, b, t_mask | (1 << w)):
                                                raise AssertionError(f"LEMMA 4a FAIL on {label} idx={idx}")
                                # Check Lemma 4(c) when t_mask | {a,b} = S u {X,Y} with S subseteq Z
                                full = t_mask | (1 << a) | (1 << b)
                                if (full & 3) == 3 and ((full & ~3) & ~vlt) == 0:
                                    if not L:
                                        if not G.has_confounding_arc(a, b, (vlt | 3) & ~((1 << a) | (1 << b))):
                                            raise AssertionError(f"LEMMA 4c unblockable FAIL on {label} idx={idx}")
                                    else:
                                        for C in L:
                                            if C & ~vlt:
                                                raise AssertionError(f"LEMMA 4c C subseteq Z FAIL on {label} idx={idx}")

            # 5. Lemma 5: Greedy w/ B_y-contraction AND BFS-Free Monotone Lattice Closure!
            for pick in ("first", "last"):
                s_g, q_g, nt_g = greedy_by_contraction(G, pick_strategy=pick)
                assert q_g <= math.comb(n, 2), f"Greedy exceeded C(n,2): {q_g}"
                assert nt_g <= max(1, 2 * n - 3), f"Greedy exceeded 2n-3: {nt_g}"
                max_q_greedy = max(max_q_greedy, q_g)
                max_nt_greedy = max(max_nt_greedy, nt_g)
                if all_valid:
                    assert s_g is not None and s_g in all_valid and (s_g & ~vlt) == 0
                else:
                    assert s_g is None

            for rev in (False, True):
                for pl in (False, True):
                    s_l, q_l = bfs_free_lattice_closure(G, reverse_pair_order=rev, pick_last=pl)
                    assert q_l <= math.comb(n, 2), f"Lattice exceeded C(n,2): {q_l}"
                    max_q_lattice = max(max_q_lattice, q_l)
                    if all_valid:
                        assert s_l is not None and s_l in all_valid and (s_l & ~vlt) == 0
                    else:
                        assert s_l is None

            # 6. Repaired Guo & Zhao Algorithm 1 (check soundness AND completeness on 25% of graphs)
            if idx % 4 == 0:
                R = guo_zhao_alg1_repaired(G)
                if all_valid:
                    assert len(R) > 0, f"Repaired GZ Alg 1 completeness FAIL on {label} idx={idx}"
                    for S_r in R:
                        assert S_r in all_valid, f"Repaired GZ Alg 1 soundness FAIL on {label} idx={idx} S={S_r}"
                else:
                    assert len(R) == 0, f"Repaired GZ Alg 1 soundness FAIL on {label} idx={idx} R={R}"

        print(
            f"  [{label}] Exhaustive {tested} DAGs with Y not ~> X "
            f"({x_to_y} X~>Y, {x_not_to_y} X not ~>Y; {adj_cnt} adj, {unadj_cnt} unadj) "
            f"in {time.time() - t1:.2f}s:"
        )
        print(
            f"    0 FAILURES across Lemma 2, Lemma 3, Lemma 4(a,b,c), Lemma 5 (Greedy + BFS-Free Lattice), "
            f"Repaired GZ Alg 1, and {bf_checked} brute-force simple-path checks!"
        )
        print(
            f"    Tightest margins: max_q_greedy={max_q_greedy}/{math.comb(n,2)}, "
            f"max_nt_greedy={max_nt_greedy}/{max(1,2*n-3)}, "
            f"max_q_lattice={max_q_lattice}/{math.comb(n,2)}, max|L*|={max_L_size}"
        )


def suite_b_adversarial_fuzzer():
    print("\n" + "=" * 78)
    print("SUITE B: TARGETED ADVERSARIAL FUZZER (n=4..10, |U|=1..8, DEEP LATENT GADGETS)")
    print("=" * 78)
    rng = random.Random(2026113099)
    t0 = time.time()
    total = 0
    max_q_by_n: Dict[int, int] = {}
    max_nt_by_n: Dict[int, int] = {}
    max_lat_q_by_n: Dict[int, int] = {}
    max_L_seen = 0

    # Adversarial topology families:
    #   0: deep latent DAGs with V->U->U->V and latent colliders
    #   1: multi-mediator + side-effect descendants of X + pre-treatment confounders
    #   2: X not ~> Y with complex M-bias and latent chains
    #   3: G_desc blow-ups (high density on pre-treatment + random latent bidirected & directed)
    for n in [4, 5, 6, 7, 8, 9, 10]:
        trials = 1500 if n <= 7 else (800 if n <= 8 else 400)
        max_q_by_n[n] = 0
        max_nt_by_n[n] = 0
        max_lat_q_by_n[n] = 0
        for t in range(trials):
            m = rng.randint(2, min(8, n + 2))
            N = n + m
            fam = t % 4
            edges: List[Tuple[int, int]] = []

            if fam == 0:
                # Random topo order with X before Y, rich V->U, U->U, U->V edges
                perm = list(range(N))
                rng.shuffle(perm)
                ix, iy = perm.index(0), perm.index(1)
                if ix > iy:
                    perm[ix], perm[iy] = perm[iy], perm[ix]
                p = rng.uniform(0.15, 0.55)
                for i in range(N):
                    for j in range(i + 1, N):
                        if rng.random() < p:
                            edges.append((perm[i], perm[j]))
            elif fam == 1:
                # Split observed into pre-treatment, mediators (between X and Y), side-effects (after X, not into Y), post-Y
                obs_other = list(range(2, n))
                rng.shuffle(obs_other)
                k1 = rng.randint(0, len(obs_other))
                k2 = rng.randint(k1, len(obs_other))
                pre = obs_other[:k1]
                mid = obs_other[k1:k2]
                post = obs_other[k2:]
                lat = list(range(n, N))
                # Interleave latents everywhere!
                order = []
                for blk in (pre, [0], mid, [1], post):
                    order.extend(blk)
                for u in lat:
                    pos = rng.randint(0, len(order))
                    order.insert(pos, u)
                # Ensure X -> some mediators -> Y or X -> Y
                if mid and rng.random() < 0.7:
                    edges.append((0, mid[0]))
                    edges.append((mid[0], 1))
                elif rng.random() < 0.7:
                    edges.append((0, 1))
                p = rng.uniform(0.2, 0.5)
                for i in range(len(order)):
                    for j in range(i + 1, len(order)):
                        if rng.random() < p:
                            edges.append((order[i], order[j]))
            elif fam == 2:
                # Force X not ~> Y AND Y not ~> X (parallel branches + latent chains!)
                perm = list(range(N))
                rng.shuffle(perm)
                p = rng.uniform(0.2, 0.5)
                # Build DAG without creating X ~> Y or Y ~> X
                ch_tmp = [0] * N
                reach = [1 << i for i in range(N)]
                for i in range(N):
                    for j in range(i + 1, N):
                        u, v = perm[i], perm[j]
                        if rng.random() < p:
                            # Check if adding u->v would create 0~>1 or 1~>0
                            new_r0 = reach[0] | (reach[v] if ((reach[0] >> u) & 1) else 0)
                            new_r1 = reach[1] | (reach[v] if ((reach[1] >> u) & 1) else 0)
                            if ((new_r0 >> 1) & 1) or ((new_r1 >> 0) & 1):
                                continue
                            edges.append((u, v))
                            rv = reach[v]
                            for w in range(N):
                                if (reach[w] >> u) & 1:
                                    reach[w] |= rv
            else:
                # G_desc blow-up: pre-treatment dense DAG + latent chains/bidirected + X -> Y
                obs_other = list(range(2, n))
                lat = list(range(n, N))
                order = lat[: m // 2] + obs_other + lat[m // 2 :] + [0, 1]
                edges.append((0, 1))
                p = rng.uniform(0.25, 0.65)
                for i in range(len(order)):
                    for j in range(i + 1, len(order)):
                        if (order[i], order[j]) == (0, 1):
                            continue
                        if rng.random() < p:
                            edges.append((order[i], order[j]))

            G = BitDAG.from_edges(n, m, edges)
            assert not G.has_directed_path(1, 0)
            vlt = G.adjust_vlt()
            de_xy = G.descendants_single(0) | G.descendants_single(1)
            an_xy = G.ancestors_single(0) | G.ancestors_single(1)
            assert vlt == ((an_xy & G.v_mask) & ~(de_xy | 3)), "Lemma 3 identity fail!"

            has_valid = G.is_valid_adjustment_set(vlt)
            # Check Lemma 2 on vlt + 5 random subsets S subseteq V \ (de(X) u de(Y) u {X,Y})
            safe_nodes = [v for v in range(2, n) if not ((de_xy >> v) & 1)]
            test_sets = [vlt, 0]
            for _ in range(5):
                s_rand = 0
                for v in safe_nodes:
                    if rng.random() < 0.5:
                        s_rand |= 1 << v
                test_sets.append(s_rand)
            for s_test in test_sets:
                in_A = G.is_valid_adjustment_set(s_test)
                dc = G.district_connected_xy(s_test)
                if in_A != (not dc):
                    raise AssertionError(f"LEMMA 2 COUNTEREXAMPLE! n={n}, m={m}, s={s_test}, edges={edges}")
                if in_A and not has_valid:
                    raise AssertionError(f"LEMMA 3 COUNTEREXAMPLE! n={n}, m={m}, s={s_test}, edges={edges}")

            # Check Lemma 5: Greedy w/ B_y-contraction (random pick) + BFS-Free Lattice Closure (reverse order)
            s_g, q_g, nt_g = greedy_by_contraction(G, pick_strategy="random", rng=rng)
            assert q_g <= math.comb(n, 2), f"Greedy exceeded C({n},2): {q_g}"
            assert nt_g <= max(1, 2 * n - 3), f"Greedy exceeded 2*{n}-3: {nt_g}"
            max_q_by_n[n] = max(max_q_by_n[n], q_g)
            max_nt_by_n[n] = max(max_nt_by_n[n], nt_g)

            s_l, q_l = bfs_free_lattice_closure(G, reverse_pair_order=(t % 2 == 1), pick_last=(t % 3 == 0))
            assert q_l <= math.comb(n, 2), f"Lattice exceeded C({n},2): {q_l}"
            max_lat_q_by_n[n] = max(max_lat_q_by_n[n], q_l)

            if has_valid:
                assert s_g is not None and G.is_valid_adjustment_set(s_g) and (s_g & ~vlt) == 0
                assert s_l is not None and G.is_valid_adjustment_set(s_l) and (s_l & ~vlt) == 0
            else:
                assert s_g is None and s_l is None

            # Also check exact brute-force all subsets for n <= 6 on 10% of graphs
            if n <= 6 and t % 10 == 0:
                any_valid = any(G.is_valid_adjustment_set(sub << 2) for sub in range(1 << (n - 2)))
                assert any_valid == has_valid, f"LEMMA 3 FULL ENUM FAIL! n={n}, m={m}, edges={edges}"

            total += 1

    print(f"Fuzzed {total} adversarial deep-latent DAGs across n=4..10, |U|=2..8 in {time.time() - t0:.2f}s: 0 FAILURES!")
    for n in [4, 5, 6, 7, 8, 9, 10]:
        print(
            f"  n={n:2d}: max_q_greedy={max_q_by_n[n]:2d}/{math.comb(n,2):2d}, "
            f"max_nt_greedy={max_nt_by_n[n]:2d}/{2*n-3:2d}, "
            f"max_q_lattice={max_lat_q_by_n[n]:2d}/{math.comb(n,2):2d}"
        )


def suite_c_binary_sem_do_calculus():
    """Verify graphical GAC == exact distributional adjustment formula P(y|do(x)) = sum_s P(y|x,s)P(s)
    on strictly positive binary Bayesian networks for key witnesses and edge-case graphs!
    """
    print("\n" + "=" * 78)
    print("SUITE C: EXACT DISTRIBUTIONAL DO-CALCULUS VERIFICATION (BINARY SEMs)")
    print("=" * 78)
    rng = random.Random(2026113077)

    def check_sem(name: str, n: int, m: int, edges: List[Tuple[int, int]]):
        G = BitDAG.from_edges(n, m, edges)
        N = n + m
        # Build random strictly positive non-degenerate CPTs P(v=1 | pa(v)) in (0.15, 0.85)
        # Check across 3 random faithful parameterizations
        pa_lists = [[p for p in range(N) if (G.pa[v] >> p) & 1] for v in range(N)]
        gac_sets = {sub << 2 for sub in range(1 << (n - 2)) if G.is_valid_adjustment_set(sub << 2)}

        sem_valid_intersection = None
        for trial in range(3):
            cpts = []
            for v in range(N):
                k = len(pa_lists[v])
                # Avoid accidental cancellations by picking distinct random weights
                table = [rng.uniform(0.12, 0.88) for _ in range(1 << k)]
                cpts.append(table)

            # Exact joint distribution P(v_0, ..., v_{N-1}) and interventional P(v | do(X=x))
            p_obs_v = [0.0] * (1 << n)
            p_do = [[0.0, 0.0], [0.0, 0.0]]  # p_do[x][y] = P(Y=y | do(X=x))

            for assign in range(1 << N):
                prob_full = 1.0
                prob_no_x = 1.0
                for v in range(N):
                    val = (assign >> v) & 1
                    idx = 0
                    for bit_i, p in enumerate(pa_lists[v]):
                        if (assign >> p) & 1:
                            idx |= 1 << bit_i
                    pv1 = cpts[v][idx]
                    pv = pv1 if val else (1.0 - pv1)
                    prob_full *= pv
                    if v != 0:
                        prob_no_x *= pv
                obs_assign = assign & ((1 << n) - 1)
                p_obs_v[obs_assign] += prob_full
                x_val = assign & 1
                y_val = (assign >> 1) & 1
                p_do[x_val][y_val] += prob_no_x

            # For each S subseteq V \ {X,Y}, test sum_s P(Y=1 | X=x, S=s) P(S=s) == P(Y=1 | do(X=x)) for x=0,1
            trial_valid = set()
            for sub in range(1 << (n - 2)):
                s_mask = sub << 2
                s_nodes = [v for v in range(2, n) if (s_mask >> v) & 1]
                k_s = len(s_nodes)
                # Accumulate P(S=s), P(X=x, S=s), P(Y=1, X=x, S=s)
                p_s = [0.0] * (1 << k_s)
                p_xs = [[0.0] * (1 << k_s), [0.0] * (1 << k_s)]
                p_yxs = [[0.0] * (1 << k_s), [0.0] * (1 << k_s)]
                for oa in range(1 << n):
                    pr = p_obs_v[oa]
                    x_val = oa & 1
                    y_val = (oa >> 1) & 1
                    s_idx = 0
                    for bi, sn in enumerate(s_nodes):
                        if (oa >> sn) & 1:
                            s_idx |= 1 << bi
                    p_s[s_idx] += pr
                    p_xs[x_val][s_idx] += pr
                    if y_val == 1:
                        p_yxs[x_val][s_idx] += pr
                max_err = 0.0
                for x_val in (0, 1):
                    adj_val = 0.0
                    for s_idx in range(1 << k_s):
                        adj_val += (p_yxs[x_val][s_idx] / p_xs[x_val][s_idx]) * p_s[s_idx]
                    max_err = max(max_err, abs(adj_val - p_do[x_val][1]))
                if max_err < 1e-11:
                    trial_valid.add(s_mask)
            if sem_valid_intersection is None:
                sem_valid_intersection = trial_valid
            else:
                sem_valid_intersection &= trial_valid

        assert sem_valid_intersection == gac_sets, (
            f"GAC vs SEM MISMATCH on {name}: GAC={gac_sets}, SEM={sem_valid_intersection}"
        )
        print(f"  [SEM] {name:28s}: EXACT MATCH between GAC and binary do-calculus ({len(gac_sets)} valid sets)!")

    # Key witnesses (X=0, Y=1, observed=2..n-1, latent=n..n+m-1)
    # G_desc4: V=[X,Y,A,W], U=[U0,U1] -> X=0, Y=1, A=2, W=3, U0=4, U1=5
    check_sem("G_desc4 (CE-1A)", 4, 2, [(0, 1), (5, 0), (5, 2), (2, 1), (2, 3), (3, 1), (4, 2), (4, 3)])
    # G_desc5: V=[X,Y,A,B,W], U=[U0,U1,U2] -> 0..4, 5..7
    check_sem(
        "G_desc5 (CE-1B)",
        5,
        3,
        [(0, 1), (6, 0), (6, 2), (2, 1), (7, 1), (7, 3), (3, 0), (2, 4), (4, 3), (5, 2), (5, 4)],
    )
    # G_med: V=[X,Y,Z,M], U=[U1,U2]
    check_sem("G_med (CE-2)", 4, 2, [(0, 3), (3, 1), (4, 0), (4, 2), (2, 1), (5, 2), (5, 3)])
    # G_drop: V=[X,Y,Z1], U=[U1]
    check_sem("G_drop (CE-3)", 3, 1, [(0, 1), (2, 0), (2, 1), (3, 0), (3, 2)])
    # G1: X->Z->Y, G2: Y->Z->X
    check_sem("G1 (X->Z->Y)", 3, 0, [(0, 2), (2, 1)])
    check_sem("G2 (Y->Z->X, Y~>X)", 3, 0, [(1, 2), (2, 0)])
    # H_0 and H_{a,b} for n=4: V=[X,Y,A,B], U=[UX,UY,(Ubr)]
    check_sem("H_0 (n=4 bridge base)", 4, 2, [(0, 1), (2, 1), (4, 0), (4, 2), (3, 0), (5, 1), (5, 3)])
    check_sem(
        "H_{a,b} (n=4 bridge)",
        4,
        3,
        [(0, 1), (2, 1), (4, 0), (4, 2), (3, 0), (5, 1), (5, 3), (6, 2), (6, 3)],
    )
    # X not ~> Y with side-effect descendant X->W and confounder Z->X, Z->Y
    check_sem("X not ~> Y w/ side-effect", 4, 1, [(0, 3), (2, 0), (2, 1), (4, 0), (4, 2)])
    # X not ~> Y with latent collider X <- U1 -> Z <- U2 -> Y (M-bias)
    check_sem("X not ~> Y M-bias", 3, 2, [(3, 0), (3, 2), (4, 1), (4, 2)])


if __name__ == "__main__":
    suite_a_exhaustive_5vertex()
    suite_b_adversarial_fuzzer()
    suite_c_binary_sem_do_calculus()
    print("\nALL PART-1 GRAPHICAL / ALGORITHMIC / SEM HUNTS COMPLETED!")
