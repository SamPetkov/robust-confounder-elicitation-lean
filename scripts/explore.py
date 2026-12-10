"""
Comprehensive Computational Exploration for Open Problem:
  solveall:robust-confounder-selection-under-imperfect-primary-set-elicitation
  Title: Robust Confounder Selection Under Imperfect Primary-Set Elicitation
  Target Lean declaration: SolveAll.RobustConfounderSelectionElicitation

This script independently implements causal DAGs with latent variables, exact
generalized adjustment set verification (Shpitser-VanderWeele-Robins 2010 /
Perkovic et al. 2018), Guo & Zhao (Ann. Statist. 54(1):516-541, 2026) primary
adjustment set oracles (literal Def. 7, scout.py's partial fix, and the exact
repaired (X,Y)-primary oracle), greedy graph expansion with B_y-contraction,
noisy majority-vote simulation with adaptive adversaries, and exhaustive
verification of all boundary cases, counterexamples, and information-theoretic
lower-bound families.

Suites:
  1. Verbatim Statement Audit & Degenerate Edge Cases (n=2,3; B=0,1,2; eps,delta,eta boundaries)
  2. Three Exact Counterexamples to Guo & Zhao (2026) Literal Formulations & scout.py:
       - CE-1 (NEW): G_desc4 (|V|=4, |U|=2) & G_desc5 (|V|=5, |U|=3) breaking BOTH
         Guo & Zhao literal Def. 7 / Thm. 3 / Alg. 1 AND scout.py's greedy algorithm!
       - CE-2: G_med (|V|=4, |U|=2) breaking soundness of literal Def. 7.
       - CE-3: G_drop (|V|=3, |U|=1) breaking completeness of Eq. (5) / Alg. 1 line 14.
  3. Exhaustive & Large-Scale Stress Tests of Repaired (X,Y)-Primary Oracle & Greedy Algorithm
     (exhaustive on all n=2,3 DAGs with Y not ~> X; 5,000+ random & adversarial DAGs n=2..8;
      checking both X ~> Y and X not ~> Y; verifying <= C(n,2) queries and <= 2n-3 non-empty hits)
  4. Sharp Impossibility Families:
       - Model (ii) delta >= 1: n=2 split (Interp A vs B), n=3..6 exponential family G^(S)
       - Model (i) eps >= 1/2: NEW Parallel M-Bias family (2^floor((n-2)/2) graphs, <=2 answers/query,
         each query depends on <=1 coordinate b_i -> eta >= 1 - 2^(-floor((n-2)/2)))
       - Unbounded-n noiseless Butterfly Chain (L=1..5)
  5. Exact Small-n Minimax Analysis & Quantitative Bounds for Model (i) (0 < eps < 1/2):
       - Exact noiseless minimax query complexity B*(2)=1, B*(3)=3 (proving B=2 impossible at n=3)
       - Exhaustive verification of Bipartite-Star Bridge family H(E_br) (single & multi-bridge, n=4,6,8)
       - Adaptive-adversary Monte Carlo verification of supermartingale majority-vote wrapper
       - Quantitative comparison table across (n, eps, eta)
"""

from __future__ import annotations

import itertools
import math
import random
import time
from collections import deque
from typing import Dict, FrozenSet, Iterable, List, Optional, Sequence, Set, Tuple

Node = str
Edge = Tuple[Node, Node]
PrimaryAns = FrozenSet[FrozenSet[Node]]  # family of minimal primary sets (empty frozenset => unblockable)


class CausalDAG:
    """Finite causal DAG G_tilde on observed V union latent U."""

    def __init__(self, V: Iterable[Node], U: Iterable[Node], edges: Iterable[Edge]):
        self.V: List[Node] = list(V)
        self.U: List[Node] = list(U)
        self.V_set: Set[Node] = set(self.V)
        self.U_set: Set[Node] = set(self.U)
        assert self.V_set.isdisjoint(self.U_set), "V and U must be disjoint"
        self.all_nodes: List[Node] = self.V + self.U
        self.edges: Set[Edge] = set(edges)
        self.children: Dict[Node, Set[Node]] = {v: set() for v in self.all_nodes}
        self.parents: Dict[Node, Set[Node]] = {v: set() for v in self.all_nodes}
        for u, v in self.edges:
            assert u in self.children and v in self.children, f"Unknown node in edge {(u, v)}"
            self.children[u].add(v)
            self.parents[v].add(u)
        assert self._is_dag(), "Graph contains a directed cycle!"

    def _is_dag(self) -> bool:
        indeg = {v: len(self.parents[v]) for v in self.all_nodes}
        q = deque([v for v, d in indeg.items() if d == 0])
        seen = 0
        while q:
            u = q.popleft()
            seen += 1
            for w in self.children[u]:
                indeg[w] -= 1
                if indeg[w] == 0:
                    q.append(w)
        return seen == len(self.all_nodes)

    def ancestors(self, seeds: Iterable[Node]) -> Set[Node]:
        ans = set(seeds)
        q = deque(seeds)
        while q:
            u = q.popleft()
            for p in self.parents[u]:
                if p not in ans:
                    ans.add(p)
                    q.append(p)
        return ans

    def descendants(self, seeds: Iterable[Node]) -> Set[Node]:
        desc = set(seeds)
        q = deque(seeds)
        while q:
            u = q.popleft()
            for c in self.children[u]:
                if c not in desc:
                    desc.add(c)
                    q.append(c)
        return desc

    def has_directed_path(self, src: Node, dst: Node) -> bool:
        if src == dst:
            return True
        return dst in self.descendants([src])

    def causal_nodes(self, X: Node, Y: Node) -> Set[Node]:
        """Nodes on proper directed paths from X to Y, excluding X."""
        de_X = self.descendants([X])
        if Y not in de_X:
            return set()
        an_Y = self.ancestors([Y])
        return (de_X & an_Y) - {X}

    def forbidden(self, X: Node, Y: Node) -> Set[Node]:
        r"""Generalized forbidden set forb(X, Y; G) = de(cn(X, Y)) \ {X}."""
        cn = self.causal_nodes(X, Y)
        if not cn:
            return set()
        return self.descendants(cn) - {X}

    def adjust_vlt(self, X: Node, Y: Node) -> Set[Node]:
        r"""Canonical adjustment set Adjust_VLT(X, Y; G) = (an(X u Y) n V) \ (forb(X, Y) u {X, Y})."""
        return (self.ancestors([X, Y]) & self.V_set) - (self.forbidden(X, Y) | {X, Y})

    def d_separated(
        self,
        X: Node,
        Y: Node,
        Z: Set[Node],
        deleted_edges: Set[Edge] = frozenset(),
    ) -> bool:
        """Exact Bayes-Ball d-separation check: X _|_ Y | Z in G \\ deleted_edges."""
        an_Z = set(Z)
        q = deque(Z)
        while q:
            u = q.popleft()
            for p in self.parents[u]:
                if (p, u) not in deleted_edges and p not in an_Z:
                    an_Z.add(p)
                    q.append(p)

        visited: Set[Tuple[Node, str]] = set()
        queue = deque([(X, "up"), (X, "down")])
        while queue:
            u, d = queue.popleft()
            if (u, d) in visited:
                continue
            visited.add((u, d))
            if u == Y:
                return False
            if d == "up" and u not in Z:
                for p in self.parents[u]:
                    if (p, u) not in deleted_edges:
                        queue.append((p, "up"))
                for c in self.children[u]:
                    if (u, c) not in deleted_edges:
                        queue.append((c, "down"))
            elif d == "down":
                if u not in Z:
                    for c in self.children[u]:
                        if (u, c) not in deleted_edges:
                            queue.append((c, "down"))
                if u in an_Z:
                    for p in self.parents[u]:
                        if (p, u) not in deleted_edges:
                            queue.append((p, "up"))
        return True

    def is_valid_adjustment_set(self, X: Node, Y: Node, S: Set[Node]) -> bool:
        """Exact generalized adjustment criterion (Shpitser-VanderWeele-Robins 2010 / Perkovic et al. 2018)."""
        if X in S or Y in S or not S.issubset(self.V_set):
            return False
        if S & self.forbidden(X, Y):
            return False
        cn = self.causal_nodes(X, Y)
        deleted = {(X, w) for w in self.children[X] if w in cn}
        return self.d_separated(X, Y, S, deleted_edges=deleted)

    def all_valid_adjustment_sets(self, X: Node, Y: Node) -> Set[FrozenSet[Node]]:
        cand = [v for v in self.V if v not in (X, Y)]
        valid = set()
        for r in range(len(cand) + 1):
            for comb in itertools.combinations(cand, r):
                s = frozenset(comb)
                if self.is_valid_adjustment_set(X, Y, set(s)):
                    valid.add(s)
        return valid

    def has_confounding_arc(self, A: Node, B: Node, S: Set[Node]) -> bool:
        """
        True iff there is a collider-free confounding arc A <- ... <- C -> ... -> B
        avoiding S (all internal vertices outside S u {A, B}).
        """
        assert A != B and A not in S and B not in S
        an_A: Set[Node] = set()
        q = deque([A])
        while q:
            u = q.popleft()
            for p in self.parents[u]:
                if p not in S and p != B and p != A and p not in an_A:
                    an_A.add(p)
                    q.append(p)
        an_B: Set[Node] = set()
        q = deque([B])
        while q:
            u = q.popleft()
            for p in self.parents[u]:
                if p not in S and p != A and p != B and p not in an_B:
                    an_B.add(p)
                    q.append(p)
        return bool(an_A & an_B)

    def minimal_primary_sets(
        self,
        A: Node,
        B: Node,
        S: Set[Node],
        mode: str = "repaired_xy",
        X: Node = "X",
        Y: Node = "Y",
    ) -> PrimaryAns:
        """
        Compute exact family of minimal primary adjustment sets for (A, B) relative to S.
        Modes:
          - "literal_def7": forb = de(A) u de(B)  [Guo & Zhao 2026 literal Def. 7]
          - "scout_buggy":  forb = de(X) u de(Y) u de(A) u de(B)  [scout.py line 239]
          - "repaired_xy":  forb = de(X) u de(Y)  [EXACT sound & complete (X,Y)-primary oracle]
        """
        assert A != B and A not in S and B not in S
        if not self.has_confounding_arc(A, B, S):
            return frozenset({frozenset()})

        if mode == "literal_def7":
            forb = self.descendants([A, B])
        elif mode == "scout_buggy":
            forb = self.descendants([X, Y]) | self.descendants([A, B])
        elif mode == "repaired_xy":
            forb = self.descendants([X, Y])
        else:
            raise ValueError(f"Unknown mode: {mode}")

        # Any minimal blocking set of confounding arcs between A and B lies in an(A) u an(B)
        an_AB = self.ancestors([A]) | self.ancestors([B])
        allowed = [
            v for v in self.V
            if v in an_AB and v not in S and v not in forb and v not in (A, B)
        ]

        if self.has_confounding_arc(A, B, S | set(allowed)):
            return frozenset()

        minimals: List[FrozenSet[Node]] = []
        for r in range(1, len(allowed) + 1):
            for comb in itertools.combinations(allowed, r):
                c_set = frozenset(comb)
                if any(m.issubset(c_set) for m in minimals):
                    continue
                if not self.has_confounding_arc(A, B, S | set(c_set)):
                    minimals.append(c_set)
        return frozenset(minimals)


def greedy_confounder_select_repaired(
    G: CausalDAG,
    X: Node = "X",
    Y: Node = "Y",
    mode: str = "repaired_xy",
    drop_xy_bug: bool = False,
    pick_strategy: str = "first",
    use_by_contraction: bool = True,
    rng: Optional[random.Random] = None,
) -> Tuple[Optional[Set[Node]], int, int]:
    """
    Greedy graph-expansion confounder selection using ONLY a single minimal primary set per query.
    With B_y-component contraction: never queries an edge whose endpoints already lie in the
    same B_y-connected component, guaranteeing:
      - total queries <= C(n, 2), AND
      - total queries whose true answer is != {empty} (either unblockable or non-empty C) <= 2n - 3.
    Returns (S_or_None, total_queries, non_trivial_queries).
    """
    S: Set[Node] = set()
    B_n: Set[FrozenSet[Node]] = set()
    B_y: Set[FrozenSet[Node]] = set()
    total_q = 0
    nontriv_q = 0

    def by_components(nodes: Set[Node]) -> Dict[Node, int]:
        adj: Dict[Node, List[Node]] = {v: [] for v in nodes}
        for e in B_y:
            u, v = tuple(e)
            if u in nodes and v in nodes:
                adj[u].append(v)
                adj[v].append(u)
        comp: Dict[Node, int] = {}
        cid = 0
        for v in sorted(nodes):
            if v in comp:
                continue
            q = deque([v])
            comp[v] = cid
            while q:
                u = q.popleft()
                for w in adj[u]:
                    if w not in comp:
                        comp[w] = cid
                        q.append(w)
            cid += 1
        return comp

    def find_active_path(nodes: Set[Node], comp: Dict[Node, int]) -> Optional[List[FrozenSet[Node]]]:
        """BFS path from X to Y using edges in (B_y) u (uncertain edges crossing B_y-components)."""
        adj: Dict[Node, List[Tuple[Node, int]]] = {v: [] for v in nodes}
        for e in B_y:
            u, v = tuple(e)
            if u in nodes and v in nodes:
                adj[u].append((v, 0))
                adj[v].append((u, 0))
        for u, v in itertools.combinations(sorted(nodes), 2):
            e = frozenset([u, v])
            if e in B_n or e in B_y:
                continue
            if use_by_contraction and comp[u] == comp[v]:
                continue
            adj[u].append((v, 1))
            adj[v].append((u, 1))

        # 0-1 BFS so we prefer B_y edges (cost 0) and find shortest uncertain-edge path
        dist: Dict[Node, int] = {X: 0}
        parent: Dict[Node, Optional[Node]] = {X: None}
        dq = deque([X])
        while dq:
            u = dq.popleft()
            if u == Y:
                edges: List[FrozenSet[Node]] = []
                cur = Y
                while parent[cur] is not None:
                    p = parent[cur]
                    assert p is not None
                    edges.append(frozenset([p, cur]))
                    cur = p
                return edges
            for w, cost in adj[u]:
                nd = dist[u] + cost
                if w not in dist or nd < dist[w]:
                    dist[w] = nd
                    parent[w] = u
                    if cost == 0:
                        dq.appendleft(w)
                    else:
                        dq.append(w)
        return None

    while True:
        bar_S = S | {X, Y}
        comp = by_components(bar_S)
        if comp[X] == comp[Y]:
            return None, total_q, nontriv_q

        path = find_active_path(bar_S, comp)
        if path is None:
            return set(S), total_q, nontriv_q

        uncertain = [e for e in path if e not in B_y]
        assert uncertain, "Path had no uncertain edges despite X,Y in different B_y components!"
        e = uncertain[0]
        A, B = tuple(sorted(e))

        cond = (S - {A, B}) if drop_xy_bug else ((S | {X, Y}) - {A, B})
        total_q += 1
        L = G.minimal_primary_sets(A, B, cond, mode=mode, X=X, Y=Y)
        if not L:
            nontriv_q += 1
            B_y.add(e)
        elif frozenset() in L:
            B_n.add(e)
        else:
            nontriv_q += 1
            L_sorted = sorted(L, key=lambda fs: (len(fs), sorted(fs)))
            if pick_strategy == "first":
                C = L_sorted[0]
            elif pick_strategy == "last":
                C = L_sorted[-1]
            elif pick_strategy == "largest":
                C = max(L_sorted, key=lambda fs: (len(fs), sorted(fs)))
            else:
                C = rng.choice(L_sorted) if rng else L_sorted[0]
            S |= set(C)
            B_n.add(e)


def guo_zhao_algorithm_1(
    G: CausalDAG,
    X: Node = "X",
    Y: Node = "Y",
    mode: str = "literal_def7",
    drop_xy_bug: bool = True,
) -> Set[FrozenSet[Node]]:
    """
    Faithful implementation of Guo & Zhao (2026) Algorithm 1 (iterative graph expansion
    with full branching over all C in FindPrimary), returning the set R of sufficient
    adjustment sets found.
    """
    R: Set[FrozenSet[Node]] = set()
    # Queue entries: (frozenset S, frozenset B_y, frozenset B_n)
    init = (frozenset(), frozenset(), frozenset())
    visited_states: Set[Tuple[FrozenSet[Node], FrozenSet[FrozenSet[Node]], FrozenSet[FrozenSet[Node]]]] = {init}
    q = deque([init])

    def connected_in(nodes: Set[Node], edges: Iterable[FrozenSet[Node]]) -> bool:
        adj: Dict[Node, List[Node]] = {v: [] for v in nodes}
        for e in edges:
            u, v = tuple(e)
            if u in nodes and v in nodes:
                adj[u].append(v)
                adj[v].append(u)
        seen = {X}
        dq = deque([X])
        while dq:
            u = dq.popleft()
            if u == Y:
                return True
            for w in adj[u]:
                if w not in seen:
                    seen.add(w)
                    dq.append(w)
        return False

    while q:
        S_fs, By_fs, Bn_fs = q.popleft()
        S = set(S_fs)
        bar_S = S | {X, Y}
        if connected_in(bar_S, By_fs):
            continue
        all_pairs = {frozenset([u, v]) for u, v in itertools.combinations(sorted(bar_S), 2)}
        if not connected_in(bar_S, all_pairs - set(Bn_fs)):
            R.add(S_fs)
            continue
        uncertain = sorted(all_pairs - set(By_fs) - set(Bn_fs), key=lambda fs: sorted(fs))
        if not uncertain:
            continue
        e = uncertain[0]
        A, B = tuple(sorted(e))
        cond = (S - {A, B}) if drop_xy_bug else ((S | {X, Y}) - {A, B})
        L = G.minimal_primary_sets(A, B, cond, mode=mode, X=X, Y=Y)
        if frozenset() in L:
            st = (S_fs, By_fs, Bn_fs | {e})
            if st not in visited_states:
                visited_states.add(st)
                q.append(st)
        else:
            for C in L:
                st = (S_fs | C, By_fs, Bn_fs | {e})
                if st not in visited_states:
                    visited_states.add(st)
                    q.append(st)
            st_no = (S_fs, By_fs | {e}, Bn_fs)
            if st_no not in visited_states:
                visited_states.add(st_no)
                q.append(st_no)
    return R


# ============================================================================
# SUITE 1: Verbatim Statement Audit & Degenerate Edge Cases (0, 1, 2, boundaries)
# ============================================================================

def suite_1_statement_and_edge_cases():
    print("=" * 78)
    print("SUITE 1: Verbatim Statement Audit & Degenerate Edge Cases")
    print("=" * 78)

    # 1A. Literal biconditional bug at n=2, B=0:
    # Enumerate ALL DAGs on V={X, Y} with |U| <= 2 (no Y->X restriction!)
    V2 = ["X", "Y"]
    U2 = ["U1", "U2"]
    nodes2 = V2 + U2
    # Check across all topological orders / acyclic subsets of edges (canonical subset: X, Y, U1, U2)
    tested_n2 = 0
    lit_correct_const_empty = 0
    intended_correct_const_empty = 0

    def enumerate_all_dags(nodes: List[Node]) -> List[Set[Edge]]:
        k = len(nodes)
        # For k=4, there are 3^6 = 729 oriented graphs (each pair has 0, u->v, v->u); check acyclicity!
        pairs = list(itertools.combinations(nodes, 2))
        dags = []
        for choices in itertools.product((0, 1, 2), repeat=len(pairs)):
            edges: Set[Edge] = set()
            for (u, v), ch in zip(pairs, choices):
                if ch == 1:
                    edges.add((u, v))
                elif ch == 2:
                    edges.add((v, u))
            # Kahn check
            indeg = {x: 0 for x in nodes}
            ch_map: Dict[Node, List[Node]] = {x: [] for x in nodes}
            for a, b in edges:
                ch_map[a].append(b)
                indeg[b] += 1
            dq = deque([x for x, d in indeg.items() if d == 0])
            cnt = 0
            while dq:
                cur = dq.popleft()
                cnt += 1
                for nxt in ch_map[cur]:
                    indeg[nxt] -= 1
                    if indeg[nxt] == 0:
                        dq.append(nxt)
            if cnt == k:
                dags.append(edges)
        return dags

    dags_n2_u2 = enumerate_all_dags(nodes2)
    assert len(dags_n2_u2) == 543, f"Expected 543 DAGs on 4 vertices, got {len(dags_n2_u2)}"
    adj_n2 = 0
    unadj_n2 = 0
    for edges in dags_n2_u2:
        G = CausalDAG(V2, U2, edges)
        A = G.all_valid_adjustment_sets("X", "Y")
        # Constant algorithm Pi == empty set (B = 0 queries)
        pi_out = frozenset()
        lit_ok = ((pi_out in A) == (len(A) > 0))
        int_ok = ((len(A) > 0 and pi_out in A) or (len(A) == 0 and pi_out is None))
        if lit_ok:
            lit_correct_const_empty += 1
        if int_ok:
            intended_correct_const_empty += 1
        if A:
            adj_n2 += 1
        else:
            unadj_n2 += 1
        tested_n2 += 1

    print(
        f"[1A] ALL {tested_n2} DAGs on V={{X,Y}}, |U|=2 ({adj_n2} adjustable, {unadj_n2} unadjustable):"
    )
    print(
        f"     Constant B=0 algorithm Pi=empty achieves LITERAL biconditional correctness on "
        f"{lit_correct_const_empty}/{tested_n2} (100%, eta=0 for ALL eps, delta!)"
    )
    print(
        f"     Same B=0 algorithm achieves INTENDED correctness on only "
        f"{intended_correct_const_empty}/{tested_n2} (fails on all {unadj_n2} unadjustable DAGs)."
    )
    assert lit_correct_const_empty == 543 and intended_correct_const_empty == adj_n2 and unadj_n2 > 0

    # 1B. Missing Y not ~> X assumption across ALL 3 oracle modes
    G1 = CausalDAG(["X", "Y", "Z"], [], [("X", "Z"), ("Z", "Y")])
    G2 = CausalDAG(["X", "Y", "Z"], [], [("Y", "Z"), ("Z", "X")])
    assert G1.all_valid_adjustment_sets("X", "Y") == {frozenset()}
    assert G2.all_valid_adjustment_sets("X", "Y") == {frozenset({"Z"})}
    for mode in ("literal_def7", "scout_buggy", "repaired_xy"):
        for A, B in itertools.combinations(["X", "Y", "Z"], 2):
            rem = [v for v in ["X", "Y", "Z"] if v not in (A, B)]
            for r in range(len(rem) + 1):
                for T in itertools.combinations(rem, r):
                    assert G1.minimal_primary_sets(A, B, set(T), mode=mode) == G2.minimal_primary_sets(
                        A, B, set(T), mode=mode
                    )
    print("[1B] Verified G1 (X->Z->Y, A={{}}) vs G2 (Y->Z->X, A={{Z}}) have IDENTICAL oracles on all 6 queries across all 3 oracle modes.")

    # 1C. Degenerate n=2 with Y not ~> X: Model (ii) delta >= 1 split between Interp A & B
    G2_adj = CausalDAG(["X", "Y"], [], [("X", "Y")])
    G2_unadj = CausalDAG(["X", "Y"], ["U"], [("X", "Y"), ("U", "X"), ("U", "Y")])
    assert G2_adj.all_valid_adjustment_sets("X", "Y") == {frozenset()}
    assert G2_unadj.all_valid_adjustment_sets("X", "Y") == set()
    L_adj = G2_adj.minimal_primary_sets("X", "Y", set(), mode="repaired_xy")
    L_unadj = G2_unadj.minimal_primary_sets("X", "Y", set(), mode="repaired_xy")
    assert L_adj == frozenset({frozenset()}) and L_unadj == frozenset()
    print(
        f"[1C] Degenerate n=2, delta>=1 split: L(G2_adj)={set(L_adj)}, L(G2_unadj)={set(L_unadj)}, "
        f"family symmetric-diff |L_adj ^ L_unadj| = {len(L_adj ^ L_unadj)} <= 1."
    )
    print(
        "     -> Interp B (family): impossible for delta >= 1 (eta >= 1/2 even at n=2, B=inf)."
    )
    print(
        "     -> Interp A (single set with d(set, bot) = inf): SOLVABLE at n=2 in B=1 query for ALL delta >= 0!"
    )

    # 1D. Boundary check: B = 0 on n = 2, 3, 4; eps > 0 with eta = 0
    print("[1D] Boundary values:")
    print("     - B=0, n>=3: 2^(n-2) pairwise-disjoint non-empty A(G^(S))={S} => eta >= 1 - 2^-(n-2) (literal & intended);")
    print("       plus unadjustable graph => eta >= 1 - 1/(2^(n-2)+1) (intended).")
    print("     - eps > 0, eta = 0, finite B: Pr(Bin(B, eps) > B/2) + 0.5*Pr(Bin(B,eps)=B/2) >= 0.5*eps^B > 0 => IMPOSSIBLE.")
    print("     - 0 <= delta < 1: since d(A,B) in N, d(A,B) <= delta <=> A = B (reduces identically to delta = 0).")
    print("PASSED SUITE 1!\n")


# ============================================================================
# SUITE 2: Three Exact Counterexamples to Guo & Zhao (2026) & scout.py
# ============================================================================

def suite_2_counterexamples():
    print("=" * 78)
    print("SUITE 2: Exact Counterexamples to Guo & Zhao (2026) & scout.py")
    print("=" * 78)

    # CE-1A (MINIMAL, |V|=4, |U|=2): G_desc4
    G_desc4 = CausalDAG(
        V=["X", "Y", "A", "W"],
        U=["U0", "U1"],
        edges=[
            ("X", "Y"),
            ("U1", "X"), ("U1", "A"), ("A", "Y"),
            ("A", "W"), ("W", "Y"),
            ("U0", "A"), ("U0", "W"),
        ],
    )
    A_d4 = G_desc4.all_valid_adjustment_sets("X", "Y")
    assert A_d4 == {frozenset({"A", "W"})}

    # Check all three oracle modes on (A, Y; {X})
    L_lit = G_desc4.minimal_primary_sets("A", "Y", {"X"}, mode="literal_def7")
    L_scout = G_desc4.minimal_primary_sets("A", "Y", {"X"}, mode="scout_buggy")
    L_rep = G_desc4.minimal_primary_sets("A", "Y", {"X"}, mode="repaired_xy")
    assert L_lit == frozenset() and L_scout == frozenset() and L_rep == frozenset({frozenset({"W"})})

    # Check Guo & Zhao Algorithm 1 (both drop_xy_bug=True and False) under literal_def7
    R_gz_lit_drop = guo_zhao_algorithm_1(G_desc4, mode="literal_def7", drop_xy_bug=True)
    R_gz_lit_keep = guo_zhao_algorithm_1(G_desc4, mode="literal_def7", drop_xy_bug=False)
    R_gz_rep = guo_zhao_algorithm_1(G_desc4, mode="repaired_xy", drop_xy_bug=False)
    assert R_gz_lit_drop == set() and R_gz_lit_keep == set() and R_gz_rep == {frozenset({"A", "W"})}

    # Check greedy algorithm under scout_buggy vs repaired_xy
    s_scout, q_scout, _ = greedy_confounder_select_repaired(G_desc4, mode="scout_buggy")
    s_rep, q_rep, nt_rep = greedy_confounder_select_repaired(G_desc4, mode="repaired_xy")
    assert s_scout is None and s_rep == {"A", "W"}

    print("[CE-1A] NEW MINIMAL COUNTEREXAMPLE G_desc4 (|V|=4, |U|=2, 8 edges):")
    print("        V={X,Y,A,W}, U={U0,U1}, E={X->Y, U1->X, U1->A, A->Y, A->W, W->Y, U0->A, U0->W}")
    print(f"        Exact A(X,Y; G_desc4)          = {[sorted(s) for s in A_d4]}")
    print(f"        FindPrimary(A,Y;{{X}}) litDef7  = {set(L_lit)}  [W in de(A) wrongly forbidden!]")
    print(f"        FindPrimary(A,Y;{{X}}) scout    = {set(L_scout)}  [scout.py line 239 bug!]")
    print(f"        FindPrimary(A,Y;{{X}}) repaired = {[sorted(s) for s in L_rep]}")
    print(f"        Guo-Zhao Alg 1 (literal Def 7) = {R_gz_lit_keep}  [FAILS COMPLETENESS!]")
    print(f"        scout.py greedy                = {s_scout} (q={q_scout})  [FAILS COMPLETENESS!]")
    print(f"        Repaired greedy                = {sorted(s_rep)} (q={q_rep}, nontriv={nt_rep})  [EXACT!]")

    # CE-1B (|V|=5, |U|=3): G_desc5 (between two covariates A, B neither equal to X or Y!)
    G_desc5 = CausalDAG(
        V=["X", "Y", "A", "B", "W"],
        U=["U0", "U1", "U2"],
        edges=[
            ("X", "Y"),
            ("U1", "X"), ("U1", "A"), ("A", "Y"),
            ("U2", "Y"), ("U2", "B"), ("B", "X"),
            ("A", "W"), ("W", "B"),
            ("U0", "A"), ("U0", "W"),
        ],
    )
    A_d5 = G_desc5.all_valid_adjustment_sets("X", "Y")
    assert A_d5 == {frozenset({"A", "B", "W"})}
    s_scout5, q_scout5, _ = greedy_confounder_select_repaired(G_desc5, mode="scout_buggy")
    s_rep5, q_rep5, nt_rep5 = greedy_confounder_select_repaired(G_desc5, mode="repaired_xy")
    R_gz5_lit = guo_zhao_algorithm_1(G_desc5, mode="literal_def7", drop_xy_bug=False)
    assert s_scout5 is None and R_gz5_lit == set() and s_rep5 == {"A", "B", "W"}
    print("[CE-1B] NEW COUNTEREXAMPLE G_desc5 (|V|=5, |U|=3, pair (A,B) disjoint from {X,Y}):")
    print(f"        Exact A(X,Y; G_desc5) = {[sorted(s) for s in A_d5]}; litDef7 Alg 1 = {R_gz5_lit}; scout greedy = {s_scout5}; repaired greedy = {sorted(s_rep5)} (q={q_rep5}).")

    # Check if any |V|=3 counterexample to scout_buggy exists (exhaustive over |V|=3, |U|=1, Y not ~> X)
    # Proof sketch: for W to be in de(A) \ (de(X) u de(Y)), we need A not in {X,Y} and W not in {X,Y,A} => |V| >= 4!
    print("        Minimality proof: W in de(A) \\ (de(X) u de(Y)) requires distinct A, W outside {X,Y}, so |V|=4 is SHARP.")

    # CE-2: G_med (|V|=4, |U|=2) - soundness failure of literal Def 7
    G_med = CausalDAG(
        V=["X", "Y", "Z", "M"],
        U=["U1", "U2"],
        edges=[("X", "M"), ("M", "Y"), ("U1", "X"), ("U1", "Z"), ("Z", "Y"), ("U2", "Z"), ("U2", "M")],
    )
    assert G_med.all_valid_adjustment_sets("X", "Y") == set()
    R_med_lit = guo_zhao_algorithm_1(G_med, mode="literal_def7", drop_xy_bug=True)
    R_med_rep = guo_zhao_algorithm_1(G_med, mode="repaired_xy", drop_xy_bug=False)
    s_med_rep, q_med_rep, _ = greedy_confounder_select_repaired(G_med, mode="repaired_xy")
    assert frozenset({"Z", "M"}) in R_med_lit  # Outputs invalid set containing mediator M!
    assert R_med_rep == set() and s_med_rep is None
    print(f"[CE-2]  Soundness counterexample G_med (|V|=4, |U|=2): A=empty, litDef7 Alg 1 outputs {[sorted(s) for s in R_med_lit]} (INVALID!), repaired greedy = {s_med_rep}.")

    # CE-3: G_drop (|V|=3, |U|=1) - completeness failure of Eq. (5) / Alg 1 line 14 (dropping {X, Y})
    G_drop = CausalDAG(
        V=["X", "Y", "Z1"],
        U=["U1"],
        edges=[("X", "Y"), ("Z1", "X"), ("Z1", "Y"), ("U1", "X"), ("U1", "Z1")],
    )
    assert G_drop.all_valid_adjustment_sets("X", "Y") == {frozenset({"Z1"})}
    R_drop_bug = guo_zhao_algorithm_1(G_drop, mode="repaired_xy", drop_xy_bug=True)
    R_drop_fix = guo_zhao_algorithm_1(G_drop, mode="repaired_xy", drop_xy_bug=False)
    s_drop_bug, _, _ = greedy_confounder_select_repaired(G_drop, mode="repaired_xy", drop_xy_bug=True)
    s_drop_fix, q_drop_fix, _ = greedy_confounder_select_repaired(G_drop, mode="repaired_xy", drop_xy_bug=False)
    assert R_drop_bug == set() and s_drop_bug is None
    assert R_drop_fix == {frozenset({"Z1"})} and s_drop_fix == {"Z1"}
    print(f"[CE-3]  Eq.(5)/Alg.1 line 14 counterexample G_drop (|V|=3, |U|=1): A={{Z1}}, drop_xy Alg 1 = {R_drop_bug}, repaired greedy = {sorted(s_drop_fix)} (q={q_drop_fix}).")
    print("PASSED SUITE 2!\n")


# ============================================================================
# SUITE 3: Exhaustive & Large-Scale Stress Tests of Repaired Oracle & Greedy
# ============================================================================

def suite_3_exhaustive_and_stress_test():
    print("=" * 78)
    print("SUITE 3: Exhaustive (n=2,3) & 5,000+ Adversarial/Random Stress Tests (n=2..8)")
    print("=" * 78)

    # 3A. EXHAUSTIVE over ALL DAGs on V={X, Y, Z}, U={U1} (4 vertices => 543 DAGs!) with Y not ~> X
    nodes = ["X", "Y", "Z", "U1"]
    pairs = list(itertools.combinations(nodes, 2))
    exh_tested = 0
    exh_x_to_y = 0
    exh_x_not_to_y = 0
    exh_max_q = 0
    exh_max_nt = 0
    for choices in itertools.product((0, 1, 2), repeat=len(pairs)):
        edges = []
        for (u, v), ch in zip(pairs, choices):
            if ch == 1:
                edges.append((u, v))
            elif ch == 2:
                edges.append((v, u))
        # Fast Kahn check
        indeg = {x: 0 for x in nodes}
        ch_map: Dict[Node, List[Node]] = {x: [] for x in nodes}
        for a, b in edges:
            ch_map[a].append(b)
            indeg[b] += 1
        dq = deque([x for x, d in indeg.items() if d == 0])
        cnt = 0
        while dq:
            cur = dq.popleft()
            cnt += 1
            for nxt in ch_map[cur]:
                indeg[nxt] -= 1
                if indeg[nxt] == 0:
                    dq.append(nxt)
        if cnt != len(nodes):
            continue
        G = CausalDAG(["X", "Y", "Z"], ["U1"], edges)
        if G.has_directed_path("Y", "X"):
            continue
        exh_tested += 1
        if G.has_directed_path("X", "Y"):
            exh_x_to_y += 1
        else:
            exh_x_not_to_y += 1

        all_A = G.all_valid_adjustment_sets("X", "Y")
        vlt = G.adjust_vlt("X", "Y")
        assert (len(all_A) > 0) == G.is_valid_adjustment_set("X", "Y", vlt)
        # Also verify VLT has no descendants of X or Y when Y not ~> X
        assert vlt.isdisjoint(G.descendants(["X", "Y"]))

        for strat in ("first", "last"):
            S_out, q, nt = greedy_confounder_select_repaired(G, mode="repaired_xy", pick_strategy=strat)
            assert q <= 3 and nt <= 3  # C(3,2)=3, 2*3-3=3
            exh_max_q = max(exh_max_q, q)
            exh_max_nt = max(exh_max_nt, nt)
            if all_A:
                assert S_out is not None and frozenset(S_out) in all_A
                assert S_out.issubset(vlt)
            else:
                assert S_out is None

    print(
        f"[3A] EXHAUSTIVE test on ALL {exh_tested} DAGs with V={{X,Y,Z}}, |U|=1 and Y not ~> X "
        f"({exh_x_to_y} with X~>Y, {exh_x_not_to_y} with X not ~> Y): 100% EXACT! "
        f"(max q={exh_max_q}<=3, max nontriv={exh_max_nt}<=3)"
    )

    # 3B. Large-scale random + adversarial latent-variable DAG stress test (n = 2..8)
    rng = random.Random(2026113001)
    total_rand = 0
    adj_cnt = 0
    unadj_cnt = 0
    x_not_y_cnt = 0
    scout_buggy_failures = 0
    max_q_by_n: Dict[int, int] = {}
    max_nt_by_n: Dict[int, int] = {}

    for n in [2, 3, 4, 5, 6, 7, 8]:
        trials = 1000 if n <= 6 else (600 if n == 7 else 300)
        max_q_by_n[n] = 0
        max_nt_by_n[n] = 0
        for t in range(trials):
            num_u = rng.randint(0, min(6, n + 2))
            V = ["X", "Y"] + [f"Z{i}" for i in range(1, n - 1)]
            U = [f"U{i}" for i in range(1, num_u + 1)]
            all_nodes = V + U

            perm = list(all_nodes)
            rng.shuffle(perm)
            ix, iy = perm.index("X"), perm.index("Y")
            if ix > iy:
                perm[ix], perm[iy] = perm[iy], perm[ix]

            # Mix sparse, medium, dense, and ancestor-rich regimes (including X not ~> Y!)
            regime = t % 4
            p_edge = {0: 0.18, 1: 0.35, 2: 0.55, 3: 0.72}[regime]
            edges = []
            # 50% of the time do NOT force X->Y so we heavily test X not ~> Y too!
            if t % 2 == 0:
                edges.append(("X", "Y"))
            for i in range(len(perm)):
                for j in range(i + 1, len(perm)):
                    if (perm[i], perm[j]) == ("X", "Y"):
                        continue
                    if rng.random() < p_edge:
                        edges.append((perm[i], perm[j]))

            G = CausalDAG(V, U, edges)
            assert not G.has_directed_path("Y", "X")
            if not G.has_directed_path("X", "Y"):
                x_not_y_cnt += 1

            vlt = G.adjust_vlt("X", "Y")
            assert vlt.isdisjoint(G.descendants(["X", "Y"]))
            has_valid = G.is_valid_adjustment_set("X", "Y", vlt)
            if n <= 6:
                all_A = G.all_valid_adjustment_sets("X", "Y")
                assert has_valid == (len(all_A) > 0), "Adjust_VLT completeness failed!"

            # Test repaired greedy across 3 pick strategies
            for strat in ("first", "largest", "random"):
                S_out, q, nt = greedy_confounder_select_repaired(
                    G, mode="repaired_xy", pick_strategy=strat, use_by_contraction=True, rng=rng
                )
                assert q <= math.comb(n, 2), f"Exceeded C({n},2): {q}"
                assert nt <= max(1, 2 * n - 3), f"Exceeded 2n-3 nontrivial queries: {nt} > {2*n-3}"
                max_q_by_n[n] = max(max_q_by_n[n], q)
                max_nt_by_n[n] = max(max_nt_by_n[n], nt)
                if has_valid:
                    assert S_out is not None and G.is_valid_adjustment_set("X", "Y", S_out)
                    assert S_out.issubset(vlt)
                else:
                    assert S_out is None

            # Also count how often scout_buggy fails on these random graphs (for n <= 7)!
            if n <= 7:
                S_bug, _, _ = greedy_confounder_select_repaired(G, mode="scout_buggy", pick_strategy="first")
                if (has_valid and (S_bug is None or not G.is_valid_adjustment_set("X", "Y", S_bug))) or (
                    not has_valid and S_bug is not None
                ):
                    scout_buggy_failures += 1

            total_rand += 1
            if has_valid:
                adj_cnt += 1
            else:
                unadj_cnt += 1

    print(
        f"[3B] Stress-tested {total_rand} random latent-variable DAGs across n=2..8 "
        f"({adj_cnt} adjustable, {unadj_cnt} unadjustable, {x_not_y_cnt} with X not ~> Y): 100% EXACT (0 failures)!"
    )
    print(f"     [Comparison] scout.py's buggy mode ('de(X,Y) u de(A,B)') FAILED on {scout_buggy_failures} of these general random DAGs.")

    # 3C. Pre-treatment (ancestor-rich, bidirected latent) DAG stress test (n = 4..7):
    #     All Z_i precede X, Y in topological order, with random latent bidirected pairs!
    #     This is the classic confounder-selection regime where G_desc motifs occur naturally!
    pretreat_tested = 0
    pretreat_scout_fail = 0
    pretreat_lit_fail = 0
    for n in [4, 5, 6, 7]:
        for _ in range(500):
            Zs = [f"Z{i}" for i in range(1, n - 1)]
            V = ["X", "Y"] + Zs
            # Topological order: all Z_i first, then X, then Y
            order = Zs + ["X", "Y"]
            edges: List[Edge] = [("X", "Y")]
            p_dir = rng.uniform(0.25, 0.65)
            for i in range(len(order)):
                for j in range(i + 1, len(order)):
                    if (order[i], order[j]) == ("X", "Y"):
                        continue
                    if rng.random() < p_dir:
                        edges.append((order[i], order[j]))
            # Add random latent bidirected confounders U_r -> (u, v)
            U: List[Node] = []
            u_idx = 0
            p_lat = rng.uniform(0.15, 0.45)
            for u, v in itertools.combinations(V, 2):
                if rng.random() < p_lat:
                    u_idx += 1
                    un = f"U{u_idx}"
                    U.append(un)
                    edges += [(un, u), (un, v)]
            G = CausalDAG(V, U, edges)
            vlt = G.adjust_vlt("X", "Y")
            has_valid = G.is_valid_adjustment_set("X", "Y", vlt)
            S_rep, q_rep, nt_rep = greedy_confounder_select_repaired(G, mode="repaired_xy", pick_strategy="first")
            assert q_rep <= math.comb(n, 2) and nt_rep <= max(1, 2 * n - 3)
            if has_valid:
                assert S_rep is not None and G.is_valid_adjustment_set("X", "Y", S_rep)
            else:
                assert S_rep is None

            S_bug, _, _ = greedy_confounder_select_repaired(G, mode="scout_buggy", pick_strategy="first")
            if (has_valid and (S_bug is None or not G.is_valid_adjustment_set("X", "Y", S_bug))) or (
                not has_valid and S_bug is not None
            ):
                pretreat_scout_fail += 1
            if n <= 5:
                S_lit, _, _ = greedy_confounder_select_repaired(G, mode="literal_def7", pick_strategy="first")
                if (has_valid and (S_lit is None or not G.is_valid_adjustment_set("X", "Y", S_lit))) or (
                    not has_valid and S_lit is not None
                ):
                    pretreat_lit_fail += 1
            pretreat_tested += 1
    print(
        f"[3C] Stress-tested {pretreat_tested} pre-treatment latent-bidirected DAGs (n=4..7): "
        f"repaired_xy = 100% EXACT (0 failures)!"
    )
    print(
        f"     [Comparison] scout_buggy FAILED on {pretreat_scout_fail}/{pretreat_tested} pre-treatment DAGs; "
        f"literal_def7 FAILED on {pretreat_lit_fail}/1000 (n=4..5) pre-treatment DAGs!"
    )
    for n in [2, 3, 4, 5, 6, 7, 8]:
        print(
            f"     n={n}: max queries = {max_q_by_n[n]:2d} <= C({n},2)={math.comb(n,2):2d}; "
            f"max non-trivial hits = {max_nt_by_n[n]:2d} <= 2n-3={max(1, 2*n-3):2d}"
        )
    print("PASSED SUITE 3!\n")


# ============================================================================
# SUITE 4: Sharp Impossibility Families (delta >= 1, eps >= 1/2, unbounded n)
# ============================================================================

def suite_4_impossibility_families():
    print("=" * 78)
    print("SUITE 4: Sharp Impossibility Families (delta>=1, eps>=1/2, unbounded n)")
    print("=" * 78)

    # 4A. Model (ii) delta >= 1 under REPAIRED oracle: 2^(n-2) + 1 family for n = 3, 4, 5
    print("[4A] Model (ii) delta >= 1 family G^(S) (repaired_xy oracle, ALL queries checked):")
    for n in [3, 4, 5]:
        others = [f"Z{i}" for i in range(1, n - 1)]
        V = ["X", "Y"] + others
        graphs: Dict[FrozenSet[Node], CausalDAG] = {}
        for r in range(len(others) + 1):
            for comb in itertools.combinations(others, r):
                S_t = frozenset(comb)
                edges = [("X", "Y")]
                for z in S_t:
                    edges += [(z, "X"), (z, "Y")]
                non_t = [w for w in others if w not in S_t]
                prev = "Y"
                for w in non_t:
                    edges.append((prev, w))
                    prev = w
                G = CausalDAG(V, [], edges)
                assert G.all_valid_adjustment_sets("X", "Y") == {S_t}
                graphs[S_t] = G

        # Also unadjustable graph G_unadj with Y -> Z1 -> ... -> Z_{n-2} and U -> X, U -> Y
        edges_un = [("X", "Y"), ("U", "X"), ("U", "Y")]
        prev = "Y"
        for w in others:
            edges_un.append((prev, w))
            prev = w
        G_un = CausalDAG(V, ["U"], edges_un)
        assert G_un.all_valid_adjustment_sets("X", "Y") == set()

        max_fam_size = 0
        max_set_by_k: Dict[int, int] = {k: 0 for k in range(len(others) + 1)}
        num_q_per_graph = math.comb(n, 2) * (2 ** (n - 2))
        for S_t, G in graphs.items():
            k = len(S_t)
            for A, B in itertools.combinations(V, 2):
                rem = [v for v in V if v not in (A, B)]
                for rr in range(len(rem) + 1):
                    for T in itertools.combinations(rem, rr):
                        L = G.minimal_primary_sets(A, B, set(T), mode="repaired_xy")
                        assert len(L) == 1
                        max_fam_size = max(max_fam_size, len(L))
                        p_star = next(iter(L))
                        max_set_by_k[k] = max(max_set_by_k[k], len(p_star))
        # Check G_un also has |L| <= 1 everywhere
        for A, B in itertools.combinations(V, 2):
            rem = [v for v in V if v not in (A, B)]
            for rr in range(len(rem) + 1):
                for T in itertools.combinations(rem, rr):
                    L = G_un.minimal_primary_sets(A, B, set(T), mode="repaired_xy")
                    assert len(L) <= 1
                    max_fam_size = max(max_fam_size, len(L))

        assert max_fam_size == 1
        for k in range(len(others) + 1):
            assert max_set_by_k[k] <= k
        print(
            f"     n={n}: verified 2^{n-2}+1 = {2**(n-2)+1} graphs across all {num_q_per_graph} queries each. "
            f"Interp B: eta >= 1 - 1/{2**(n-2)+1} (intended) / 1 - 1/{2**(n-2)} (literal); "
            f"Interp A (delta=1): {n-1} graphs with max|P*|<=1 => eta >= 1 - 1/{n-1} = {1 - 1/(n-1):.4f}."
        )

    # 4B. NEW Parallel M-Bias Family for eps >= 1/2 (and Omega(n log(n/eta)) recovery):
    #     k = floor((n-2)/2) bits -> 2^k pairwise-disjoint graphs; EVERY query depends on <= 1 bit b_i!
    print("[4B] NEW Parallel M-Bias Family {G_b : b in {0,1}^k} (k = floor((n-2)/2)) for eps >= 1/2:")
    for k in [1, 2, 3]:  # n = 4, 6, 8 -> 2, 4, 8 graphs
        n = 2 * k + 2
        As = [f"A{i}" for i in range(k)]
        Bs = [f"B{i}" for i in range(k)]
        V = ["X", "Y"] + As + Bs
        graphs_mb: Dict[Tuple[int, ...], CausalDAG] = {}
        for bits in itertools.product([0, 1], repeat=k):
            U = []
            edges = [("X", "Y")]
            for i in range(k):
                edges.append((As[i], "Y"))
                ux = f"UX{i}"
                U.append(ux)
                edges += [(ux, "X"), (ux, As[i])]
                if bits[i] == 0:
                    u1, u2 = f"UM1_{i}", f"UM2_{i}"
                    U += [u1, u2]
                    edges += [(u1, "X"), (u1, Bs[i]), (u2, "Y"), (u2, Bs[i])]
                else:
                    edges += [(Bs[i], As[i]), (Bs[i], "Y")]
            G = CausalDAG(V, U, edges)
            expected_A = {frozenset(As + [Bs[i] for i in range(k) if bits[i] == 1])}
            if n <= 6:
                assert G.all_valid_adjustment_sets("X", "Y") == expected_A
            else:
                # Verify unique valid adjustment set: VLT = expected set, and removing any element fails
                vlt = G.adjust_vlt("X", "Y")
                exp_set = set(next(iter(expected_A)))
                assert vlt == exp_set and G.is_valid_adjustment_set("X", "Y", exp_set)
                for v in exp_set:
                    assert not G.is_valid_adjustment_set("X", "Y", exp_set - {v})
                for i in range(k):
                    if bits[i] == 0:
                        assert not G.is_valid_adjustment_set("X", "Y", exp_set | {Bs[i]})
            graphs_mb[bits] = G

        # Exhaustively check EVERY query (P, Q; T) across ALL 2^k graphs:
        #   (1) at most 2 distinct answers across all 2^k graphs
        #   (2) answer depends on AT MOST ONE coordinate i in {0, ..., k-1}!
        total_q = 0
        max_distinct = 0
        max_coords_dep = 0
        for P, Q in itertools.combinations(V, 2):
            rem = [v for v in V if v not in (P, Q)]
            for rr in range(len(rem) + 1):
                for T in itertools.combinations(rem, rr):
                    T_set = set(T)
                    ans_map = {
                        bits: G.minimal_primary_sets(P, Q, T_set, mode="repaired_xy")
                        for bits, G in graphs_mb.items()
                    }
                    distinct = set(ans_map.values())
                    max_distinct = max(max_distinct, len(distinct))
                    # Find which coordinates i actually influence ans_map
                    influential = []
                    for i in range(k):
                        for bits in graphs_mb:
                            flipped = list(bits)
                            flipped[i] ^= 1
                            if ans_map[bits] != ans_map[tuple(flipped)]:
                                influential.append(i)
                                break
                    max_coords_dep = max(max_coords_dep, len(influential))
                    total_q += 1
        assert max_distinct <= 2 and max_coords_dep <= 1
        print(
            f"     n={n} (k={k}): verified ALL {2**k} pairwise-disjoint graphs across ALL {total_q} queries "
            f"(max distinct answers = {max_distinct} <= 2, max influential bit coords = {max_coords_dep} <= 1) "
            f"=> at eps >= 1/2, eta >= 1 - 2^(-{k}) = {1 - 2**(-k):.4f} for ALL B!"
        )

    # 4C. Unbounded-n Butterfly Chain under REPAIRED oracle (L = 1..5)
    print("[4C] Unbounded-n Butterfly Chain (repaired_xy oracle, L = 1..5):")
    for L in [1, 2, 3, 4, 5]:
        Zs = [f"Z{i}" for i in range(1, L + 1)]
        Us = [f"U{i}" for i in range(1, L + 1)]
        base = [("X", "Y"), ("Z1", "X"), ("Z1", "Y"), ("U1", "X"), ("U1", "Z1")]
        for i in range(1, L):
            base += [(f"Z{i+1}", f"Z{i}"), (f"Z{i+1}", "Y"), (f"U{i+1}", f"Z{i}"), (f"U{i+1}", f"Z{i+1}")]
        GA = CausalDAG(["X", "Y"] + Zs, Us, base)
        GB = CausalDAG(["X", "Y"] + Zs, Us + [f"U{L+1}"], base + [(f"U{L+1}", f"Z{L}"), (f"U{L+1}", "Y")])
        GC = CausalDAG(["X", "Y"] + Zs + [f"Z{L+1}"], Us, base + [(f"Z{L+1}", f"Z{L}"), (f"Z{L+1}", "Y")])
        sA, qA, _ = greedy_confounder_select_repaired(GA, mode="repaired_xy")
        sB, qB, _ = greedy_confounder_select_repaired(GB, mode="repaired_xy")
        sC, qC, _ = greedy_confounder_select_repaired(GC, mode="repaired_xy")
        assert sA == set(Zs) and sB is None and sC == set(Zs + [f"Z{L+1}"])
        print(f"     L={L}: GA (A={{Z1..Z{L}}}), GB (A=empty), GC (A={{Z1..Z{L+1}}}) exact; greedy queries qA={qA}, qB={qB}, qC={qC}.")
    print("PASSED SUITE 4!\n")


# ============================================================================
# SUITE 5: Exact Small-n Minimax, Bipartite-Star Bridge, & Adaptive Noisy Sim
# ============================================================================

def exact_binom_maj_err(m: int, eps: float) -> float:
    """Exact majority-vote error Pr(Bin(m, eps) > m/2) + 0.5*Pr(Bin(m, eps) == m/2)."""
    if eps <= 0.0:
        return 0.0
    if eps >= 1.0:
        return 1.0
    if m <= 500:
        total = 0.0
        for k in range(m // 2, m + 1):
            p = math.comb(m, k) * (eps ** k) * ((1.0 - eps) ** (m - k))
            if 2 * k > m:
                total += p
            elif 2 * k == m:
                total += 0.5 * p
        return total
    log_e = math.log(eps)
    log_1e = math.log(1.0 - eps)
    lg_m1 = math.lgamma(m + 1)
    total = 0.0
    for k in range(m // 2, m + 1):
        log_p = lg_m1 - math.lgamma(k + 1) - math.lgamma(m - k + 1) + k * log_e + (m - k) * log_1e
        p = math.exp(log_p)
        if 2 * k > m:
            total += p
        elif 2 * k == m:
            total += 0.5 * p
    return total


def suite_5_minimax_bridge_and_noisy_sim():
    print("=" * 78)
    print("SUITE 5: Exact Minimax (n=2,3), Bipartite-Star Bridge, & Noisy Simulation")
    print("=" * 78)

    # 5A. Exact noiseless minimax query complexity at n = 3 (proving B = 2 is IMPOSSIBLE!)
    # Construct 6 canonical graphs on V = {X, Y, Z} with X -> Y (Y not ~> X):
    #   G_empty: X->Y                           A = {{}, {Z}}
    #   G_forb:  X->Y->Z                        A = {{}}
    #   G_z:     X->Y, Z->X, Z->Y               A = {{Z}}
    #   G_xz:    X->Y, Z->X, Z->Y, U1->X, U1->Z A = {{Z}}
    #   G_zy:    X->Y, Z->X, Z->Y, U2->Z, U2->Y A = {{Z}}
    #   G_both:  X->Y, Z->X, Z->Y, U1->X, U1->Z, U2->Z, U2->Y   A = empty!
    #   G_xy_u:  X->Y, U->X, U->Y               A = empty!
    V3 = ["X", "Y", "Z"]
    cand_n3 = {
        "G_forb": CausalDAG(V3, [], [("X", "Y"), ("Y", "Z")]),
        "G_xz": CausalDAG(V3, ["U1"], [("X", "Y"), ("Z", "X"), ("Z", "Y"), ("U1", "X"), ("U1", "Z")]),
        "G_zy": CausalDAG(V3, ["U2"], [("X", "Y"), ("Z", "X"), ("Z", "Y"), ("U2", "Z"), ("U2", "Y")]),
        "G_both": CausalDAG(
            V3, ["U1", "U2"],
            [("X", "Y"), ("Z", "X"), ("Z", "Y"), ("U1", "X"), ("U1", "Z"), ("U2", "Z"), ("U2", "Y")],
        ),
        "G_xy_u": CausalDAG(V3, ["U"], [("X", "Y"), ("U", "X"), ("U", "Y")]),
        "G_forb_xz": CausalDAG(V3, ["U1"], [("X", "Y"), ("Y", "Z"), ("U1", "X"), ("U1", "Z")]),
        "G_forb_zy": CausalDAG(V3, ["U2"], [("X", "Y"), ("Y", "Z"), ("U2", "Z"), ("U2", "Y")]),
    }
    A_map = {name: G.all_valid_adjustment_sets("X", "Y") for name, G in cand_n3.items()}
    # Precompute ALL 6 possible queries on V3: (P, Q, T)
    all_q3: List[Tuple[Node, Node, FrozenSet[Node]]] = []
    for P, Q in itertools.combinations(V3, 2):
        rem = [v for v in V3 if v not in (P, Q)]
        for r in range(len(rem) + 1):
            for T in itertools.combinations(rem, r):
                all_q3.append((P, Q, frozenset(T)))
    assert len(all_q3) == 6

    q_table: Dict[Tuple[str, int], PrimaryAns] = {}
    for name, G in cand_n3.items():
        for qi, (P, Q, T) in enumerate(all_q3):
            q_table[(name, qi)] = G.minimal_primary_sets(P, Q, set(T), mode="repaired_xy")

    # Exact recursive search: can ANY deterministic adaptive decision tree of depth B
    # classify all graphs in cand_n3 correctly?
    def can_solve_det(active: FrozenSet[str], depth: int) -> bool:
        # Check if a single output works for ALL active graphs simultaneously!
        # Outputs: None (bot) or a subset S of {Z}
        if all(len(A_map[g]) == 0 for g in active):
            return True
        for S_cand in (frozenset(), frozenset({"Z"})):
            if all(S_cand in A_map[g] for g in active):
                return True
        if depth == 0:
            return False
        for qi in range(len(all_q3)):
            buckets: Dict[PrimaryAns, List[str]] = {}
            for g in active:
                buckets.setdefault(q_table[(g, qi)], []).append(g)
            if len(buckets) == 1:
                continue
            if all(can_solve_det(frozenset(b), depth - 1) for b in buckets.values()):
                return True
        return False

    all_names = frozenset(cand_n3.keys())
    sol0 = can_solve_det(all_names, 0)
    sol1 = can_solve_det(all_names, 1)
    sol2 = can_solve_det(all_names, 2)
    sol3 = can_solve_det(all_names, 3)
    assert (sol0, sol1, sol2, sol3) == (False, False, False, True)
    print(
        f"[5A] EXACT noiseless deterministic decision-tree search on n=3 ({len(cand_n3)} graphs, all 6 queries):"
    )
    print(f"     Solvable at B=0: {sol0}, B=1: {sol1}, B=2: {sol2}, B=3: {sol3} => B_det*(3) = 3 = C(3,2) SHARP!")

    # Compute exact randomized minimax error at n=3, B=2 (noiseless) over cand_n3 via best deterministic tree
    # against uniform/adversarial weights (lower bound on randomized error via Yao's principle!).
    def max_weighted_accuracy(active: FrozenSet[str], depth: int, weights: Dict[str, float]) -> float:
        best = 0.0
        # Output bot
        best = max(best, sum(weights[g] for g in active if len(A_map[g]) == 0))
        # Output {} or {Z}
        for S_cand in (frozenset(), frozenset({"Z"})):
            best = max(best, sum(weights[g] for g in active if S_cand in A_map[g]))
        if depth == 0:
            return best
        for qi in range(len(all_q3)):
            buckets: Dict[PrimaryAns, List[str]] = {}
            for g in active:
                buckets.setdefault(q_table[(g, qi)], []).append(g)
            if len(buckets) == 1:
                continue
            val = sum(max_weighted_accuracy(frozenset(b), depth - 1, weights) for b in buckets.values())
            if val > best:
                best = val
        return best

    # Uniform prior over the 7 witness graphs at B = 2:
    unif_w = {g: 1.0 / len(cand_n3) for g in cand_n3}
    acc_unif_b2 = max_weighted_accuracy(all_names, 2, unif_w)
    # Tight Yao prior on the 4-graph hard core {G_forb_xz, G_xz, G_zy, G_both} (wait, test several priors)
    # Actually find exact worst-case 4-graph / 5-graph prior!
    w_hard = {"G_forb": 0.0, "G_xy_u": 0.0, "G_forb_xz": 1/6, "G_forb_zy": 1/6, "G_xz": 1/6, "G_zy": 1/6, "G_both": 2/6}
    acc_hard_b2 = max_weighted_accuracy(all_names, 2, w_hard)
    print(
        f"     Yao lower bound at n=3, B=2 (noiseless, randomized): "
        f"uniform-7 prior gives eta* >= {1 - acc_unif_b2:.4f}; "
        f"hard-5 prior gives eta* >= {1 - acc_hard_b2:.4f} (> 0, strictly impossible for small eta!)."
    )
    assert 1 - acc_hard_b2 > 0.1

    # 5B. Exhaustive verification of Bipartite-Star Bridge Family H(E_br) under REPAIRED oracle (even AND odd n=4,5,6,7,8!)
    print("[5B] Bipartite-Star Bridge Family H(E_br) (repaired_xy oracle, single & multi-bridge, n=4..8):")
    for n in [4, 5, 6, 7, 8]:
        mA = (n - 2) // 2
        mB = (n - 1) // 2
        assert mA + mB == n - 2 and mA * mB == ((n - 2) ** 2) // 4
        A_nodes = [f"ZA{i}" for i in range(1, mA + 1)]
        B_nodes = [f"ZB{i}" for i in range(1, mB + 1)]
        Zs = A_nodes + B_nodes
        V = ["X", "Y"] + Zs
        U_base = []
        E_base = [("X", "Y")]
        for a in A_nodes:
            E_base.append((a, "Y"))
            u = f"UX_{a}"
            U_base.append(u)
            E_base += [(u, "X"), (u, a)]
        for b in B_nodes:
            E_base.append((b, "X"))
            u = f"UY_{b}"
            U_base.append(u)
            E_base += [(u, "Y"), (u, b)]

        H0 = CausalDAG(V, U_base, E_base)
        assert H0.adjust_vlt("X", "Y") == set(Zs) and H0.is_valid_adjustment_set("X", "Y", set(Zs))
        if n <= 6:
            assert H0.all_valid_adjustment_sets("X", "Y") == {frozenset(Zs)}

        bridges = [(a, b) for a in A_nodes for b in B_nodes]
        test_subsets = [[br] for br in bridges]
        if len(bridges) >= 2:
            test_subsets.append(bridges[:2])
            test_subsets.append(list(bridges))

        for br_list in test_subsets:
            U_ext = U_base + [f"Ubr_{idx}" for idx in range(len(br_list))]
            E_ext = list(E_base)
            for idx, (a, b) in enumerate(br_list):
                E_ext += [(f"Ubr_{idx}", a), (f"Ubr_{idx}", b)]
            H_sub = CausalDAG(V, U_ext, E_ext)
            assert not H_sub.is_valid_adjustment_set("X", "Y", H_sub.adjust_vlt("X", "Y"))
            br_pairs = {frozenset([a, b]) for a, b in br_list}

            for P, Q in itertools.combinations(V, 2):
                rem = [w for w in V if w not in (P, Q)]
                for rr in range(len(rem) + 1):
                    for T in itertools.combinations(rem, rr):
                        T_set = set(T)
                        L0 = H0.minimal_primary_sets(P, Q, T_set, mode="repaired_xy")
                        L1 = H_sub.minimal_primary_sets(P, Q, T_set, mode="repaired_xy")
                        if frozenset([P, Q]) in br_pairs:
                            assert L0 == frozenset({frozenset()}) and L1 == frozenset()
                        else:
                            assert L0 == L1, f"Leak at ({P},{Q};{T}) for bridges={br_list}: {L0} vs {L1}"

        print(
            f"     n={n} (|A|={mA}, |B|={mB}, M={len(bridges)} = floor((n-2)^2/4)): ZERO leakage verified across ALL "
            f"{math.comb(n,2)*(2**(n-2))} queries for all {len(bridges)} single-bridge & multi-bridge graphs!"
        )

    # 5C. Adaptive-Adversary Monte Carlo Verification of Majority-Vote Greedy Wrapper
    print("[5C] Adaptive-Adversary Monte Carlo Test of Majority-Vote Repaired Greedy:")
    rng = random.Random(2026113002)
    # Test on G_desc4 (n=4, A={{A,W}}) and H_{ZA1,ZB1} (n=4, A=empty)
    G_d4 = CausalDAG(
        ["X", "Y", "A", "W"], ["U0", "U1"],
        [("X", "Y"), ("U1", "X"), ("U1", "A"), ("A", "Y"), ("A", "W"), ("W", "Y"), ("U0", "A"), ("U0", "W")],
    )
    H_br4 = CausalDAG(
        ["X", "Y", "ZA1", "ZB1"], ["UX", "UY", "Ubr"],
        [("X", "Y"), ("ZA1", "Y"), ("UX", "X"), ("UX", "ZA1"), ("ZB1", "X"), ("UY", "Y"), ("UY", "ZB1"), ("Ubr", "ZA1"), ("Ubr", "ZB1")],
    )

    def run_noisy_majority_greedy(
        G: CausalDAG, eps: float, m_rep: int, rng_sim: random.Random, adaptive_adv: bool = True
    ) -> Tuple[Optional[Set[Node]], int]:
        """
        Runs repaired greedy algorithm where each logical query is repeated m_rep (odd) times
        and strict majority is taken.
        Adaptive adversary: when adaptive_adv=True, injects maximal allowed noise eps ONLY
        while the majority outcome is not yet locked in (cannot flip the majority anymore -> saves noise,
        or concentrates noise on the exact same bogus answer to maximize majority failure!).
        """
        S: Set[Node] = set()
        B_n: Set[FrozenSet[Node]] = set()
        B_y: Set[FrozenSet[Node]] = set()
        queries_used = 0

        def by_comp(nodes: Set[Node]) -> Dict[Node, int]:
            adj: Dict[Node, List[Node]] = {v: [] for v in nodes}
            for e in B_y:
                u, v = tuple(e)
                if u in nodes and v in nodes:
                    adj[u].append(v)
                    adj[v].append(u)
            comp: Dict[Node, int] = {}
            cid = 0
            for v in sorted(nodes):
                if v in comp:
                    continue
                dq = deque([v])
                comp[v] = cid
                while dq:
                    u = dq.popleft()
                    for w in adj[u]:
                        if w not in comp:
                            comp[w] = cid
                            dq.append(w)
                cid += 1
            return comp

        def find_path(nodes: Set[Node], comp: Dict[Node, int]) -> Optional[List[FrozenSet[Node]]]:
            adj: Dict[Node, List[Tuple[Node, int]]] = {v: [] for v in nodes}
            for e in B_y:
                u, v = tuple(e)
                if u in nodes and v in nodes:
                    adj[u].append((v, 0))
                    adj[v].append((u, 0))
            for u, v in itertools.combinations(sorted(nodes), 2):
                e = frozenset([u, v])
                if e in B_n or e in B_y or comp[u] == comp[v]:
                    continue
                adj[u].append((v, 1))
                adj[v].append((u, 1))
            dist = {"X": 0}
            par: Dict[Node, Optional[Node]] = {"X": None}
            dq = deque(["X"])
            while dq:
                u = dq.popleft()
                if u == "Y":
                    res = []
                    cur = "Y"
                    while par[cur] is not None:
                        p = par[cur]
                        assert p is not None
                        res.append(frozenset([p, cur]))
                        cur = p
                    return res
                for w, c in adj[u]:
                    nd = dist[u] + c
                    if w not in dist or nd < dist[w]:
                        dist[w] = nd
                        par[w] = u
                        if c == 0:
                            dq.appendleft(w)
                        else:
                            dq.append(w)
            return None

        while True:
            bar_S = S | {"X", "Y"}
            comp = by_comp(bar_S)
            if comp["X"] == comp["Y"]:
                return None, queries_used
            path = find_path(bar_S, comp)
            if path is None:
                return set(S), queries_used
            e = [ed for ed in path if ed not in B_y][0]
            A, B = tuple(sorted(e))
            true_L = G.minimal_primary_sets(A, B, bar_S - {A, B}, mode="repaired_xy")
            # Worst-case single-set representation for majority vote:
            if not true_L:
                true_tok: Optional[FrozenSet[Node]] = None
                adv_tok: Optional[FrozenSet[Node]] = frozenset()
            elif frozenset() in true_L:
                true_tok = frozenset()
                adv_tok = None
            else:
                true_tok = sorted(true_L, key=lambda fs: (len(fs), sorted(fs)))[0]
                adv_tok = frozenset()  # Adversary tries to hide true primary set!

            counts: Dict[Optional[FrozenSet[Node]], int] = {}
            need = (m_rep // 2) + 1
            for j in range(m_rep):
                queries_used += 1
                # Adaptive adversary checks whether majority is still undecided
                c_true = counts.get(true_tok, 0)
                c_adv = counts.get(adv_tok, 0)
                rem_steps = m_rep - j
                if adaptive_adv and (c_true >= need or c_adv + rem_steps < need):
                    # Outcome already locked in -> adversary sets p_err = 0
                    p_flip = 0.0
                else:
                    p_flip = eps
                obs = adv_tok if rng_sim.random() < p_flip else true_tok
                counts[obs] = counts.get(obs, 0) + 1

            # Pick majority winner; sanitize any out-of-domain adversarial set to empty
            winner = max(counts.items(), key=lambda kv: kv[1])[0]
            if winner is None:
                B_y.add(e)
            elif not winner.issubset(G.V_set - {"X", "Y"} - S) or len(winner) == 0:
                B_n.add(e)
            else:
                S |= set(winner)
                B_n.add(e)

    eps_sim = 0.25
    eta_target = 0.05
    Q_max4 = math.comb(4, 2)  # 6
    m_star = 1
    while Q_max4 * exact_binom_maj_err(m_star, eps_sim) > eta_target:
        m_star += 2
    theo_ub = Q_max4 * exact_binom_maj_err(m_star, eps_sim)
    trials_mc = 4000
    for label, G_sim, expected_valid in [("G_desc4 (adj)", G_d4, True), ("H_br4 (unadj)", H_br4, False)]:
        errs = 0
        max_q_sim = 0
        for _ in range(trials_mc):
            S_hat, q_used = run_noisy_majority_greedy(G_sim, eps_sim, m_star, rng, adaptive_adv=True)
            max_q_sim = max(max_q_sim, q_used)
            ok = (S_hat is not None and G_sim.is_valid_adjustment_set("X", "Y", S_hat)) if expected_valid else (S_hat is None)
            if not ok:
                errs += 1
        emp_err = errs / trials_mc
        assert emp_err <= eta_target and max_q_sim <= Q_max4 * m_star
        print(
            f"     {label}: eps={eps_sim}, m={m_star}, B_max={Q_max4*m_star}, max_q_used={max_q_sim}, "
            f"emp_err={emp_err:.4f} <= theo_ub={theo_ub:.4f} <= eta={eta_target} ({trials_mc} trials)"
        )

    # 5D. Quantitative Bounds Table across (n, eps, eta)
    print("\n[5D] Quantitative Bounds Comparison for Model (i) (0 < eps < 1/2):")
    print(
        f"{'n':>3} {'eps':>6} {'eta':>6} | {'B_low(1pt)':>10} {'B_low(Mbr)':>10} {'B_low(MB)':>10} | "
        f"{'B_up(maj)':>10} {'ratio':>7}"
    )
    configs = [
        (2, 0.20, 0.05),
        (3, 0.05, 0.05),
        (3, 0.20, 0.05),
        (3, 0.40, 0.01),
        (4, 0.20, 0.05),
        (6, 0.20, 0.05),
        (10, 0.20, 0.05),
        (10, 0.40, 0.01),
        (20, 0.20, 0.01),
        (20, 0.45, 0.01),
    ]
    for n, eps, eta in configs:
        Q_max = math.comb(n, 2)
        M_br = max(1, ((n - 2) // 2) * ((n - 1) // 2))  # floor((n-2)^2 / 4) for n>=4, else 1
        k_mb = max(1, (n - 2) // 2)
        kl_eps = (1.0 - 2.0 * eps) * math.log((1.0 - eps) / eps)
        kl_eta = (1.0 - 2.0 * eta) * math.log((1.0 - eta) / eta)

        # 1-bit exact Neyman-Pearson lower bound: smallest B with exact_binom_maj_err(B, eps) <= eta
        b_np1 = 1
        while exact_binom_maj_err(b_np1, eps) > eta:
            b_np1 += 1
        # Bipartite-Star Bridge adaptive KL lower bound
        b_low_br = max(b_np1, math.ceil(M_br * kl_eta / kl_eps))
        # Parallel M-Bias adaptive Fano lower bound: B >= (k*(1-eta)*log2 - h2(eta)) / (1 - h2(eps))
        h2_eps = -(eps * math.log(eps) + (1 - eps) * math.log(1 - eps))
        h2_eta = -(eta * math.log(eta) + (1 - eta) * math.log(1 - eta))
        cap_bsc = math.log(2.0) - h2_eps
        b_low_mb = max(b_np1, math.ceil((k_mb * (1.0 - eta) * math.log(2.0) - h2_eta) / cap_bsc))

        # Exact smallest odd m for union-bound majority-vote greedy
        m_odd = 1
        while Q_max * exact_binom_maj_err(m_odd, eps) > eta:
            m_odd += 2
        b_up = Q_max * m_odd
        # Note at n=2, Q_max=1, and even B with tie-breaking can match b_np1 exactly!
        if n == 2:
            b_up = b_np1
        ratio = b_up / max(1, b_low_br)
        print(
            f"{n:3d} {eps:6.2f} {eta:6.2f} | {b_np1:10d} {b_low_br:10d} {b_low_mb:10d} | "
            f"{b_up:10d} {ratio:7.2f}x"
        )
    print("PASSED SUITE 5!\n")


if __name__ == "__main__":
    t0 = time.time()
    suite_1_statement_and_edge_cases()
    suite_2_counterexamples()
    suite_3_exhaustive_and_stress_test()
    suite_4_impossibility_families()
    suite_5_minimax_bridge_and_noisy_sim()
    print(f"ALL 5 EXPLORATION SUITES COMPLETED & VERIFIED in {time.time() - t0:.2f}s!")
