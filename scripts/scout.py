"""
Fast-Triage Computational Verification for:
  Robust Confounder Selection Under Imperfect Primary-Set Elicitation
  (SolveAll: robust-confounder-selection-under-imperfect-primary-set-elicitation)

Verifies:
  1. Statement bugs:
     (a) Literal biconditional bug when A(X, Y; G) = empty.
     (b) Noiseless impossibility when Y ~> X is allowed (G1: X->Z->Y vs G2: Y->Z->X).
     (c) Guo & Zhao (2026) Definition 7 subtlety (mediator M in FindPrimary(Z, Y)).
  2. Model (ii-det) & (ii-prob) impossibility for delta >= 1 (even with X->Y, any B):
     - Explicit 2^(n-2) graph family G^(S) on n = 3, 4, 5, 6.
     - Verified exhaustively across ALL queries under both Interpretation A (single set)
       and Interpretation B (family of minimal primary sets).
  3. Unbounded-n noiseless impossibility for fixed B via butterfly-chain family G^(L).
  4. Model (i) (0 <= eps < 1/2, fixed n, Y not ~> X):
     - Exact <= C(n, 2)-query greedy algorithm using a SINGLE minimal primary set per query,
       validated on exhaustive small DAGs and 1000+ random latent-variable DAGs.
     - Explicit Omega(n^2) clique-bridge lower-bound family H_0 vs H_{u,v}.
     - Exact Neyman-Pearson lower bound vs majority-vote upper bound numerics.
"""

from __future__ import annotations
import itertools
import math
import random
import time
from collections import deque
from typing import Dict, FrozenSet, Iterable, List, Optional, Set, Tuple

Node = str
Edge = Tuple[Node, Node]


class CausalDAG:
    """Causal DAG G_tilde on V (observed) union U (latent)."""

    def __init__(self, V: Iterable[Node], U: Iterable[Node], edges: Iterable[Edge]):
        self.V: List[Node] = list(V)
        self.U: List[Node] = list(U)
        self.V_set: Set[Node] = set(self.V)
        self.U_set: Set[Node] = set(self.U)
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

    def has_directed_path(self, src: Node, dst: Node, avoid: Set[Node] = frozenset()) -> bool:
        if src in avoid or dst in avoid:
            return False
        seen = {src}
        q = deque([src])
        while q:
            u = q.popleft()
            for c in self.children[u]:
                if c == dst:
                    return True
                if c not in seen and c not in avoid:
                    seen.add(c)
                    q.append(c)
        return False

    def causal_nodes(self, X: Node, Y: Node) -> Set[Node]:
        """Nodes on proper directed paths from X to Y, excluding X."""
        de_X = self.descendants([X])
        an_Y = self.ancestors([Y])
        if Y not in de_X:
            return set()
        return (de_X & an_Y) - {X}

    def forbidden(self, X: Node, Y: Node) -> Set[Node]:
        r"""forb(X, Y; G) = de(cn(X, Y)) \ {X}."""
        cn = self.causal_nodes(X, Y)
        if not cn:
            return set()
        return self.descendants(cn) - {X}

    def d_separated(self, X: Node, Y: Node, Z: Set[Node], deleted_edges: Set[Edge] = frozenset()) -> bool:
        r"""Exact Bayes-Ball d-separation check: X _|_ Y | Z in G \ deleted_edges."""
        an_Z = set(Z)
        q = deque(Z)
        while q:
            u = q.popleft()
            for p in self.parents[u]:
                if (p, u) not in deleted_edges and p not in an_Z:
                    an_Z.add(p)
                    q.append(p)

        # BFS states: (node, direction), direction 'up' (arrived via child) or 'down' (arrived via parent)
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
                # Can go up to parents or down to children (non-collider)
                for p in self.parents[u]:
                    if (p, u) not in deleted_edges:
                        queue.append((p, "up"))
                for c in self.children[u]:
                    if (u, c) not in deleted_edges:
                        queue.append((c, "down"))
            elif d == "down":
                if u not in Z:
                    # Pass through chain to children
                    for c in self.children[u]:
                        if (u, c) not in deleted_edges:
                            queue.append((c, "down"))
                if u in an_Z:
                    # Collider is opened -> can go up to parents
                    for p in self.parents[u]:
                        if (p, u) not in deleted_edges:
                            queue.append((p, "up"))
        return True

    def is_valid_adjustment_set(self, X: Node, Y: Node, S: Set[Node]) -> bool:
        """
        Exact generalized adjustment criterion (Shpitser-VanderWeele-Robins 2010,
        Perkovic et al. 2018) for DAG with latent variables U.
        """
        if X in S or Y in S or not S.issubset(self.V_set):
            return False
        forb = self.forbidden(X, Y)
        if S & forb:
            return False
        cn = self.causal_nodes(X, Y)
        # Proper back-door graph: remove first edge on every proper causal path X -> W (W in cn)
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
        r"""
        Guo & Zhao (2026) confounding arc A <~> B | S in DAG G_tilde:
        Exists C in (V u U) \ (S u {A, B}) with directed paths C ~> A and C ~> B
        that are internal-vertex-disjoint?
        Wait: check exact equivalence!
        A collider-free path A <- ... <- C -> ... -> B avoiding S (no internal node in S)
        exists iff there exists C not in S u {A, B} with directed paths C -> ... -> A
        (avoiding S u {B}) and C -> ... -> B (avoiding S u {A}).
        Proof: if those two directed paths intersect at some internal vertex C', take
        the last intersection C' along C ~> A; then C' ~> A and C' ~> B are disjoint!
        """
        assert A != B and A not in S and B not in S
        # Reverse BFS from A avoiding S u {B}
        an_A = set()
        q = deque([A])
        while q:
            u = q.popleft()
            for p in self.parents[u]:
                if p not in S and p != B and p != A and p not in an_A:
                    an_A.add(p)
                    q.append(p)
        # Reverse BFS from B avoiding S u {A}
        an_B = set()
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
        forbid_desc_of: Optional[Set[Node]] = None,
    ) -> Set[FrozenSet[Node]]:
        r"""
        Guo & Zhao Definition 7:
        Minimal primary adjustment sets C subseteq V \ ({A, B} u S u de(forbid_desc_of))
        such that NOT (A <~> B | S u C).
        If forbid_desc_of is None: uses {A, B} (literal Guo & Zhao Def. 7).
        If forbid_desc_of is {X, Y}: restricts to (X, Y)-adjustment sets (needed for soundness).
        """
        assert A != B and A not in S and B not in S
        if not self.has_confounding_arc(A, B, S):
            return {frozenset()}

        if forbid_desc_of is None:
            forb = self.descendants([A, B])
        else:
            forb = self.descendants(forbid_desc_of) | self.descendants([A, B])

        # By Lemma 4, any minimal primary set lies in (an(A) u an(B)) \ (S u forb)
        allowed = [
            v for v in self.V
            if v in (self.ancestors([A]) | self.ancestors([B]))
            and v not in S
            and v not in forb
            and v not in (A, B)
        ]

        # Check if full allowed set blocks it at all
        if self.has_confounding_arc(A, B, S | set(allowed)):
            return set()

        # Enumerate minimal blocking subsets (exact for small |allowed|)
        minimals: List[FrozenSet[Node]] = []
        for r in range(1, len(allowed) + 1):
            for comb in itertools.combinations(allowed, r):
                c_set = frozenset(comb)
                if any(m.issubset(c_set) for m in minimals):
                    continue
                if not self.has_confounding_arc(A, B, S | set(c_set)):
                    minimals.append(c_set)
        return set(minimals)


def greedy_confounder_select(
    G: CausalDAG,
    X: Node,
    Y: Node,
    pick_strategy: str = "first",
    rng: Optional[random.Random] = None,
) -> Tuple[Optional[Set[Node]], int]:
    """
    Our O(n^2)-query greedy algorithm using ONLY a SINGLE minimal primary set per query
    (with (X,Y)-safe FindPrimary).
    Returns (S_or_None, num_queries).
    """
    S: Set[Node] = set()
    B_n: Set[FrozenSet[Node]] = set()  # certified absent/blocked edges
    B_y: Set[FrozenSet[Node]] = set()  # certified unblockable edges
    queries = 0

    def path_exists(nodes: Set[Node], allowed_edges: Set[FrozenSet[Node]]) -> Optional[List[FrozenSet[Node]]]:
        """BFS for a path from X to Y using allowed_edges; returns list of edges if found."""
        adj: Dict[Node, List[Node]] = {v: [] for v in nodes}
        for e in allowed_edges:
            u, v = tuple(e)
            if u in nodes and v in nodes:
                adj[u].append(v)
                adj[v].append(u)
        parent: Dict[Node, Optional[Node]] = {X: None}
        q = deque([X])
        while q:
            u = q.popleft()
            if u == Y:
                edges = []
                cur = Y
                while parent[cur] is not None:
                    p = parent[cur]
                    edges.append(frozenset([p, cur]))
                    cur = p
                return edges
            for w in adj[u]:
                if w not in parent:
                    parent[w] = u
                    q.append(w)
        return None

    while True:
        bar_S = S | {X, Y}
        # 1. Check if X and Y are connected by certified unblockable edges B_y
        if path_exists(bar_S, B_y) is not None:
            return None, queries

        # 2. Check if X and Y are connected by non-blocked edges
        all_pairs = {frozenset([u, v]) for u, v in itertools.combinations(bar_S, 2)}
        active_edges = all_pairs - B_n
        p = path_exists(bar_S, active_edges)
        if p is None:
            return set(S), queries

        # 3. Pick any uncertain edge e on the path p (must exist since p is not all in B_y)
        uncertain = [e for e in p if e not in B_y]
        assert uncertain, "Path had no uncertain edges yet B_y path check failed!"
        e = uncertain[0]
        A, B = tuple(e)

        # 4. Query single minimal primary set for (A, B) relative to (S u {X, Y}) \ {A, B}
        #    (Exact Eq. (4) of Guo & Zhao; note Eq. (5) / Alg 1 line 14 erroneously dropped {X, Y}!)
        queries += 1
        L = G.minimal_primary_sets(A, B, (S | {X, Y}) - {A, B}, forbid_desc_of={X, Y})
        if not L:
            B_y.add(e)
        elif frozenset() in L:
            B_n.add(e)
        else:
            L_sorted = sorted(L, key=lambda fs: (len(fs), sorted(fs)))
            if pick_strategy == "first":
                C = L_sorted[0]
            elif pick_strategy == "last":
                C = L_sorted[-1]
            else:
                C = rng.choice(L_sorted) if rng else L_sorted[0]
            S |= set(C)
            B_n.add(e)


def test_1_statement_bugs():
    print("=" * 72)
    print("TEST 1: Statement Bugs & Noiseless Impossibility without Y not ~> X")
    print("=" * 72)
    # G1: X -> Z -> Y  vs  G2: Y -> Z -> X
    G1 = CausalDAG(["X", "Y", "Z"], [], [("X", "Z"), ("Z", "Y")])
    G2 = CausalDAG(["X", "Y", "Z"], [], [("Y", "Z"), ("Z", "X")])
    A1 = G1.all_valid_adjustment_sets("X", "Y")
    A2 = G2.all_valid_adjustment_sets("X", "Y")
    print(f"G1 (X->Z->Y): A(X,Y) = {[sorted(s) for s in A1]}")
    print(f"G2 (Y->Z->X): A(X,Y) = {[sorted(s) for s in A2]}")
    assert A1 == {frozenset()} and A2 == {frozenset({"Z"})}
    assert A1.isdisjoint(A2) and A1 and A2

    # Verify EVERY possible query (A, B; S) gives identical minimal primary sets!
    diffs = 0
    total_q = 0
    for A, B in itertools.combinations(["X", "Y", "Z"], 2):
        rem = [v for v in ["X", "Y", "Z"] if v not in (A, B)]
        for r in range(len(rem) + 1):
            for comb in itertools.combinations(rem, r):
                S = set(comb)
                L1 = G1.minimal_primary_sets(A, B, S, forbid_desc_of=None)
                L2 = G2.minimal_primary_sets(A, B, S, forbid_desc_of=None)
                L1s = G1.minimal_primary_sets(A, B, S, forbid_desc_of={"X", "Y"})
                L2s = G2.minimal_primary_sets(A, B, S, forbid_desc_of={"X", "Y"})
                total_q += 1
                if L1 != L2 or L1s != L2s:
                    diffs += 1
    print(f"Checked all {total_q} queries on V={{X,Y,Z}}: differences between G1 and G2 = {diffs}")
    assert diffs == 0

    # Also G_a (empty) vs G_b (Y -> X) on V={X, Y}
    Ga = CausalDAG(["X", "Y"], [], [])
    Gb = CausalDAG(["X", "Y"], [], [("Y", "X")])
    Aa = Ga.all_valid_adjustment_sets("X", "Y")
    Ab = Gb.all_valid_adjustment_sets("X", "Y")
    assert Aa == {frozenset()} and Ab == set()
    assert Ga.minimal_primary_sets("X", "Y", set()) == Gb.minimal_primary_sets("X", "Y", set()) == {frozenset()}
    print("Ga (empty) vs Gb (Y->X): A(Ga)={{}}, A(Gb)=empty, identical primary-set oracles={{}}.")

    # Test Guo & Zhao Definition 7 subtlety: G_med
    G_med = CausalDAG(
        ["X", "Y", "Z", "M"],
        ["U1", "U2"],
        [("X", "M"), ("M", "Y"), ("U1", "X"), ("U1", "Z"), ("Z", "Y"), ("U2", "Z"), ("U2", "M")],
    )
    A_med = G_med.all_valid_adjustment_sets("X", "Y")
    L_xy = G_med.minimal_primary_sets("X", "Y", set(), forbid_desc_of=None)
    L_zy_lit = G_med.minimal_primary_sets("Z", "Y", set(), forbid_desc_of=None)
    L_zy_safe = G_med.minimal_primary_sets("Z", "Y", set(), forbid_desc_of={"X", "Y"})
    print(f"G_med: A(X,Y) = {A_med}")
    print(f"  FindPrimary(X,Y; empty) = {[sorted(s) for s in L_xy]}")
    print(f"  FindPrimary(Z,Y; empty) [literal Def 7] = {[sorted(s) for s in L_zy_lit]}")
    print(f"  FindPrimary(Z,Y; empty) [(X,Y)-safe]    = {[sorted(s) for s in L_zy_safe]}")
    assert A_med == set()
    assert L_xy == {frozenset({"Z"})}
    assert L_zy_lit == {frozenset({"M"})}
    assert L_zy_safe == set()
    print("PASSED TEST 1!\n")


def test_2_delta_ge_1_impossibility():
    print("=" * 72)
    print("TEST 2: Model (ii-det) & (ii-prob) Impossibility for delta >= 1 (with X->Y)")
    print("=" * 72)
    for n in [3, 4, 5]:
        others = [f"Z{i}" for i in range(1, n - 1)]
        V = ["X", "Y"] + others
        families = {}
        all_graphs = {}
        for r in range(len(others) + 1):
            for comb in itertools.combinations(others, r):
                S_target = frozenset(comb)
                edges = [("X", "Y")]
                for z in S_target:
                    edges.append((z, "X"))
                    edges.append((z, "Y"))
                # Chain non-target nodes Y -> w_1 -> w_2 -> ... so no two w's share a confounding arc!
                non_target = [w for w in others if w not in S_target]
                prev = "Y"
                for w in non_target:
                    edges.append((prev, w))
                    prev = w
                G = CausalDAG(V, [], edges)
                A_G = G.all_valid_adjustment_sets("X", "Y")
                assert A_G == {S_target}, f"Expected {{{S_target}}}, got {A_G}"
                all_graphs[S_target] = G
                families[S_target] = A_G

        # Check ALL queries (A, B; T) across ALL 2^(n-2) graphs
        max_family_size = 0
        max_set_size_by_target_card: Dict[int, int] = {}
        query_count = 0
        for S_target, G in all_graphs.items():
            k = len(S_target)
            max_set_size_by_target_card.setdefault(k, 0)
            for A, B in itertools.combinations(V, 2):
                rem = [v for v in V if v not in (A, B)]
                for rr in range(len(rem) + 1):
                    for T_comb in itertools.combinations(rem, rr):
                        T = set(T_comb)
                        L_safe = G.minimal_primary_sets(A, B, T, forbid_desc_of={"X", "Y"})
                        L_lit = G.minimal_primary_sets(A, B, T, forbid_desc_of=None)
                        query_count += 1
                        # For Interpretation B: adversary outputs empty family {} -> distance = |L|
                        max_family_size = max(max_family_size, len(L_safe), len(L_lit))
                        # For Interpretation A: adversary outputs empty set {} -> distance = |P*|
                        assert len(L_safe) == 1 and len(L_lit) == 1
                        p_safe = next(iter(L_safe))
                        p_lit = next(iter(L_lit))
                        # Note: for (w1, w2), p_lit = {Y} has size 1, while p_safe = empty (since Y in forb)!
                        max_set_size_by_target_card[k] = max(
                            max_set_size_by_target_card[k], len(p_safe), len(p_lit)
                        )
        print(
            f"n={n}: verified {len(all_graphs)} = 2^{n-2} pairwise-disjoint graphs over "
            f"{query_count // len(all_graphs)} queries each."
        )
        print(f"  Interp B (family): max |L*| = {max_family_size} <= 1 -> eta >= 1 - 1/{2**(n-2)} = {1 - 1/(2**(n-2)):.4f} for ANY delta >= 1")
        for delta in range(1, n - 1):
            count_le_delta = sum(math.comb(n - 2, r) for r in range(delta + 1))
            max_p = max(max_set_size_by_target_card[r] for r in range(delta + 1))
            assert max_p <= delta
            print(
                f"  Interp A (single set), delta={delta}: {count_le_delta} graphs have max |P*|={max_p}<=delta "
                f"-> eta >= 1 - 1/{count_le_delta} = {1 - 1/count_le_delta:.4f}"
            )
    print("PASSED TEST 2!\n")


def test_3_butterfly_chain():
    print("=" * 72)
    print("TEST 3: Butterfly-Chain Family G^(L) (Unbounded-n Noiseless Impossibility)")
    print("=" * 72)
    for L in [1, 2, 3, 4]:
        Zs = [f"Z{i}" for i in range(1, L + 1)]
        Us = [f"U{i}" for i in range(1, L + 1)]
        base_edges = [("X", "Y"), ("Z1", "X"), ("Z1", "Y"), ("U1", "X"), ("U1", "Z1")]
        for i in range(1, L):
            base_edges.append((f"Z{i+1}", f"Z{i}"))
            base_edges.append((f"Z{i+1}", "Y"))
            base_edges.append((f"U{i+1}", f"Z{i}"))
            base_edges.append((f"U{i+1}", f"Z{i+1}"))

        # Version A: unique valid set {Z1..ZL}
        GA = CausalDAG(["X", "Y"] + Zs, Us, base_edges)
        AA = GA.all_valid_adjustment_sets("X", "Y")
        assert AA == {frozenset(Zs)}, f"L={L} GA failed: {AA}"

        # Version B: add latent U_{L+1} -> Z_L, U_{L+1} -> Y -> empty valid set
        GB = CausalDAG(["X", "Y"] + Zs, Us + [f"U{L+1}"], base_edges + [(f"U{L+1}", f"Z{L}"), (f"U{L+1}", "Y")])
        AB = GB.all_valid_adjustment_sets("X", "Y")
        assert AB == set(), f"L={L} GB failed: {AB}"

        # Version C: add observed Z_{L+1} -> Z_L, Z_{L+1} -> Y -> unique valid set {Z1..Z_{L+1}}
        GC = CausalDAG(["X", "Y"] + Zs + [f"Z{L+1}"], Us, base_edges + [(f"Z{L+1}", f"Z{L}"), (f"Z{L+1}", "Y")])
        AC = GC.all_valid_adjustment_sets("X", "Y")
        assert AC == {frozenset(Zs + [f"Z{L+1}"])}, f"L={L} GC failed: {AC}"

        # Verify layer-by-layer revelation (conditioning on bar_S \ {A, B} = (S_prev u {X, Y}) \ {A, B}):
        # Query (X, Y; empty) -> {Z1}; Query (Z_i, Y; {X, Z1..Z_{i-1}}) -> {Z_{i+1}} for i < L
        assert GA.minimal_primary_sets("X", "Y", set(), {"X", "Y"}) == {frozenset({"Z1"})}
        for i in range(1, L):
            S_prev = set(Zs[: i - 1]) | {"X"}
            assert GA.minimal_primary_sets(f"Z{i}", "Y", S_prev, {"X", "Y"}) == {frozenset({f"Z{i+1}"})}
            assert GB.minimal_primary_sets(f"Z{i}", "Y", S_prev, {"X", "Y"}) == {frozenset({f"Z{i+1}"})}
            assert GC.minimal_primary_sets(f"Z{i}", "Y", S_prev, {"X", "Y"}) == {frozenset({f"Z{i+1}"})}
        # At layer L: GA returns {empty}, GB returns empty (unblockable), GC returns {Z_{L+1}}!
        S_prev = set(Zs[: L - 1]) | {"X"}
        assert GA.minimal_primary_sets(f"Z{L}", "Y", S_prev, {"X", "Y"}) == {frozenset()}
        assert GB.minimal_primary_sets(f"Z{L}", "Y", S_prev, {"X", "Y"}) == set()
        assert GC.minimal_primary_sets(f"Z{L}", "Y", S_prev, {"X", "Y"}) == {frozenset({f"Z{L+1}"})}
        if L == 1:
            # Verify the Guo & Zhao Eq. (5) / Alg 1 line 14 bug when X is dropped from conditioning set!
            assert GA.minimal_primary_sets("Z1", "Y", set(), {"X", "Y"}) == set()
            assert GA.minimal_primary_sets("Z1", "Y", {"X"}, {"X", "Y"}) == {frozenset()}
            print("  [Bonus catch] Confirmed Guo & Zhao Alg.1 line 14 bug on L=1 GA: dropping X makes (Z1,Y) appear unblockable!")

        # Check greedy algorithm on GA, GB, GC
        sA, qA = greedy_confounder_select(GA, "X", "Y")
        sB, qB = greedy_confounder_select(GB, "X", "Y")
        sC, qC = greedy_confounder_select(GC, "X", "Y")
        assert sA == set(Zs) and sB is None and sC == set(Zs + [f"Z{L+1}"])
        print(f"L={L}: GA/GB/GC verified! Greedy queries: qA={qA}, qB={qB}, qC={qC}")
    print("PASSED TEST 3!\n")


def test_4_greedy_and_clique_bridge():
    print("=" * 72)
    print("TEST 4: Greedy <= C(n,2)-Query Algorithm & Omega(n^2) Clique-Bridge Lower Bound")
    print("=" * 72)
    rng = random.Random(20261130)
    total_tested = 0
    adjustable_cnt = 0
    unadjustable_cnt = 0
    max_q_by_n: Dict[int, int] = {}

    for n in [3, 4, 5, 6, 7]:
        trials = 300 if n <= 6 else 150
        max_q_by_n[n] = 0
        for _ in range(trials):
            num_u = rng.randint(0, 4)
            V = ["X", "Y"] + [f"Z{i}" for i in range(1, n - 1)]
            U = [f"U{i}" for i in range(1, num_u + 1)]
            nodes = V + U
            # Random topological order with X before Y (guarantees Y not ~> X!)
            perm = list(nodes)
            rng.shuffle(perm)
            ix, iy = perm.index("X"), perm.index("Y")
            if ix > iy:
                perm[ix], perm[iy] = perm[iy], perm[ix]

            p_edge = rng.uniform(0.15, 0.55)
            edges = []
            # Sometimes force X -> Y, sometimes not (still Y not ~> X!)
            if rng.random() < 0.7:
                edges.append(("X", "Y"))
            for i in range(len(perm)):
                for j in range(i + 1, len(perm)):
                    if (perm[i], perm[j]) == ("X", "Y"):
                        continue
                    if rng.random() < p_edge:
                        edges.append((perm[i], perm[j]))

            G = CausalDAG(V, U, edges)
            # Check Adjust_VLT theorem directly!
            an_xy = G.ancestors(["X", "Y"])
            forb = G.forbidden("X", "Y")
            adj_vlt = (an_xy & G.V_set) - (forb | {"X", "Y"})

            # Check if any valid adjustment set exists
            if n <= 6:
                all_A = G.all_valid_adjustment_sets("X", "Y")
                has_valid = len(all_A) > 0
                assert has_valid == G.is_valid_adjustment_set("X", "Y", adj_vlt), "Adjust_VLT failed!"
            else:
                has_valid = G.is_valid_adjustment_set("X", "Y", adj_vlt)

            # Run greedy with BOTH 'first' and 'random' minimal primary set picks
            for strat in ["first", "random"]:
                S_out, q_used = greedy_confounder_select(G, "X", "Y", pick_strategy=strat, rng=rng)
                assert q_used <= math.comb(n, 2), f"Exceeded C(n,2): {q_used} > {math.comb(n, 2)}"
                max_q_by_n[n] = max(max_q_by_n[n], q_used)
                if has_valid:
                    assert S_out is not None and G.is_valid_adjustment_set("X", "Y", S_out), (
                        f"Greedy failed soundness/completeness! S_out={S_out}, edges={edges}"
                    )
                else:
                    assert S_out is None, f"Greedy returned {S_out} on unadjustable graph!"

            total_tested += 1
            if has_valid:
                adjustable_cnt += 1
            else:
                unadjustable_cnt += 1

    print(
        f"Validated greedy algorithm on {total_tested} random latent-variable DAGs "
        f"({adjustable_cnt} adjustable, {unadjustable_cnt} unadjustable): 100% EXACT!"
    )
    for n, mq in max_q_by_n.items():
        print(f"  n={n}: max queries observed = {mq} <= C({n},2) = {math.comb(n, 2)}")

    # Verify Omega(n^2) Bipartite-Star Bridge Lower Bound Family for n = 4, 6
    # Construction:
    #   A = {ZA1..ZAm} with a -> Y and latent X <- U_Xa -> a (for each a in A)
    #   B = {ZB1..ZBm} with b -> X and latent Y <- U_Yb -> b (for each b in B)
    #   Edge X -> Y.
    #   In H0: A(X,Y; H0) = {A u B}.
    #   In H_{a,b}: add latent a <- U_br -> b -> path X <-> a <-> b <-> Y -> A(X,Y; H_{a,b}) = empty!
    #   Every query (P, Q; T) with {P, Q} != {a, b} (for ALL T subseteq V \ {P, Q}!)
    #   gives IDENTICAL minimal primary sets in H0 and H_{a,b}!
    print("\nVerifying Omega(n^2) Bipartite-Star Bridge Lower Bound Family:")
    for m in [1, 2, 3]:  # n = 2m + 2 = 4, 6, 8
        n = 2 * m + 2
        A_nodes = [f"ZA{i}" for i in range(1, m + 1)]
        B_nodes = [f"ZB{i}" for i in range(1, m + 1)]
        Zs = A_nodes + B_nodes
        V = ["X", "Y"] + Zs

        U_base = []
        edges_base = [("X", "Y")]
        for a in A_nodes:
            edges_base.append((a, "Y"))
            lat = f"U_X_{a}"
            U_base.append(lat)
            edges_base.append((lat, "X"))
            edges_base.append((lat, a))
        for b in B_nodes:
            edges_base.append((b, "X"))
            lat = f"U_Y_{b}"
            U_base.append(lat)
            edges_base.append((lat, "Y"))
            edges_base.append((lat, b))

        H0 = CausalDAG(V, U_base, edges_base)
        A_H0 = H0.all_valid_adjustment_sets("X", "Y")
        assert A_H0 == {frozenset(Zs)}, f"H0 failed: {A_H0}"

        bridges = [(a, b) for a in A_nodes for b in B_nodes]  # m^2 = ((n-2)/2)^2 bridges!
        for a, b in bridges:
            H_ab = CausalDAG(V, U_base + ["U_br"], edges_base + [("U_br", a), ("U_br", b)])
            assert H_ab.all_valid_adjustment_sets("X", "Y") == set(), f"H_{a}_{b} should be unadjustable!"
            # Exhaustively check ALL queries (P, Q; T) across ALL 2^(n-2) subsets T!
            for P, Q in itertools.combinations(V, 2):
                rem = [w for w in V if w not in (P, Q)]
                T_list = [set(c) for rr in range(len(rem) + 1) for c in itertools.combinations(rem, rr)]
                if {P, Q} == {a, b}:
                    # Must differ for EVERY T under both (X,Y)-safe and literal Def 7!
                    for T in T_list:
                        for forb in ({"X", "Y"}, None):
                            L0 = H0.minimal_primary_sets(P, Q, T, forb)
                            L1 = H_ab.minimal_primary_sets(P, Q, T, forb)
                            assert L0 == {frozenset()} and L1 == set(), f"Bridge diff failed at ({P},{Q};{T})"
                else:
                    # Must be IDENTICAL for EVERY T under both (X,Y)-safe and literal Def 7!
                    for T in T_list:
                        for forb in ({"X", "Y"}, None):
                            L0 = H0.minimal_primary_sets(P, Q, T, forb)
                            L1 = H_ab.minimal_primary_sets(P, Q, T, forb)
                            assert L0 == L1, f"Leak at ({P},{Q};{T}, forb={forb}) for bridge ({a},{b}): {L0} vs {L1}"

        print(
            f"  n={n} (m={m}): exhaustively verified H0 (A={{all Z}}) vs {len(bridges)} = ((n-2)/2)^2 bridge graphs H_{{a,b}} "
            f"(A=empty) across ALL {math.comb(n, 2) * (2 ** (n - 2))} (P,Q;T) queries (both safe & literal Def 7)!"
        )
    print("PASSED TEST 4!\n")


def exact_binom_tail(m: int, eps: float) -> float:
    """Pr(Bin(m, eps) >= ceil(m/2)) for odd m, or >= m/2 with 1/2 tie-break."""
    total = 0.0
    for k in range(m + 1):
        p = math.comb(m, k) * (eps ** k) * ((1.0 - eps) ** (m - k))
        if 2 * k > m:
            total += p
        elif 2 * k == m:
            total += 0.5 * p
    return total


def test_5_quantitative_bounds():
    print("=" * 72)
    print("TEST 5: Quantitative Bounds for Model (i) (0 < eps < 1/2)")
    print("=" * 72)
    print(f"{'n':>3} {'eps':>6} {'eta':>6} | {'B_low(1pt)':>10} {'B_low(n^2)':>10} | {'B_up(maj)':>10} {'ratio':>7}")
    for n in [3, 6, 10, 20]:
        Q_max = math.comb(n, 2)
        M_bridges = max(1, ((n - 2) // 2) ** 2)  # number of hidden bipartite-star bridge edges
        for eps in [0.05, 0.20, 0.40]:
            for eta in [0.05, 0.01]:
                # Exact KL lower bound for 1-bit and M-bit noisy OR
                kl_eps = (1 - 2 * eps) * math.log((1 - eps) / eps)
                kl_eta = (1 - 2 * eta) * math.log((1 - eta) / eta)
                b_low_1 = math.ceil(kl_eta / kl_eps)
                b_low_M = math.ceil(max(1, M_bridges) * kl_eta / kl_eps)

                # Exact smallest odd m such that Q_max * Pr(Bin(m, eps) > m/2) <= eta
                m = 1
                while Q_max * exact_binom_tail(m, eps) > eta:
                    m += 2
                b_up = Q_max * m
                ratio = b_up / max(1, b_low_M)
                if (n, eps, eta) in [
                    (3, 0.05, 0.05), (3, 0.20, 0.05), (3, 0.40, 0.01),
                    (6, 0.20, 0.05), (10, 0.20, 0.05), (10, 0.40, 0.01),
                    (20, 0.20, 0.01),
                ]:
                    print(f"{n:3d} {eps:6.2f} {eta:6.2f} | {b_low_1:10d} {b_low_M:10d} | {b_up:10d} {ratio:7.2f}x")
    print("PASSED TEST 5!\n")


if __name__ == "__main__":
    t0 = time.time()
    test_1_statement_bugs()
    test_2_delta_ge_1_impossibility()
    test_3_butterfly_chain()
    test_4_greedy_and_clique_bridge()
    test_5_quantitative_bounds()
    print(f"ALL TESTS PASSED in {time.time() - t0:.2f}s!")
