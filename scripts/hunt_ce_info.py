"""
Adversarial Counterexample Hunter (Part 2: Non-Deterministic Single-Set Oracle LP Hunt,
3-Valued Projection Indistinguishability, Exact Small-n Minimax, Adaptive-Adversary DP,
and Parameter-Corner Sweep of Quantitative Bounds)
for solveall:robust-confounder-selection-under-imperfect-primary-set-elicitation.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from collections import defaultdict
from typing import Dict, FrozenSet, List, Optional, Sequence, Set, Tuple

import numpy as np
from scipy.optimize import linprog

from hunt_ce import BitDAG, enumerate_all_dags_5


def all_queries(n: int) -> List[Tuple[int, int, int]]:
    qs = []
    for a in range(n):
        for b in range(a + 1, n):
            rem = [v for v in range(n) if v != a and v != b]
            for r in range(len(rem) + 1):
                for comb in itertools.combinations(rem, r):
                    t = 0
                    for v in comb:
                        t |= 1 << v
                    qs.append((a, b, t))
    return qs


def valid_answers_nondet(G: BitDAG, a: int, b: int, t: int) -> FrozenSet[Optional[int]]:
    """Under a non-deterministic single-set oracle:
    - If L* = empty (unblockable): valid noiseless answers = {None} (bot).
    - Else: valid noiseless answers = frozenset(L*) (each C in L* is a valid noiseless answer).
    """
    L = G.minimal_primary_sets_repaired(a, b, t)
    if not L:
        return frozenset({None})
    return frozenset(L)


def proj3_answer(G: BitDAG, a: int, b: int, t: int) -> int:
    """3-valued projection recoverable with error -> 0 for ANY eps < 1/2 even under non-deterministic single-set oracle:
    0 = no confounding arc (L* = {0}), 1 = unblockable (L* = empty), 2 = blockable with non-empty minimal primary sets.
    """
    L = G.minimal_primary_sets_repaired(a, b, t)
    if not L:
        return 1
    if 0 in L:
        return 0
    return 2


def lp_min_coupling_eps(valid_sets: List[FrozenSet[Optional[int]]]) -> float:
    """Exact LP for min_{mu in Delta(Sigma)} max_{i=1..M} (1 - mu(V_i)).
    Equivalently: max t s.t. sum_{a in V_i} mu_a >= t for all i, sum_a mu_a = 1, mu_a >= 0.
    Returns eps* = 1 - t*.
    """
    # Fast check: common element in all V_i -> eps* = 0
    common = set(valid_sets[0])
    for vs in valid_sets[1:]:
        common &= vs
        if not common:
            break
    if common:
        return 0.0

    alphabet = sorted({a for vs in valid_sets for a in vs}, key=lambda x: (-1 if x is None else x))
    k = len(alphabet)
    idx_map = {a: i for i, a in enumerate(alphabet)}
    M = len(valid_sets)
    # Variables: [mu_0, ..., mu_{k-1}, t]; minimize -t
    c = np.zeros(k + 1)
    c[k] = -1.0
    # Constraints: -sum_{a in V_i} mu_a + t <= 0
    A_ub = np.zeros((M, k + 1))
    b_ub = np.zeros(M)
    for i, vs in enumerate(valid_sets):
        for a in vs:
            A_ub[i, idx_map[a]] = -1.0
        A_ub[i, k] = 1.0
    A_eq = np.zeros((1, k + 1))
    A_eq[0, :k] = 1.0
    b_eq = np.array([1.0])
    bounds = [(0.0, 1.0)] * (k + 1)
    res = linprog(c, A_ub=A_ub, b_ub=b_ub, A_eq=A_eq, b_eq=b_eq, bounds=bounds, method="highs")
    assert res.success, f"LP failed: {res.message}"
    t_star = -res.fun
    return max(0.0, 1.0 - t_star)


def suite_1_nondet_single_set_hunt():
    print("=" * 78)
    print("HUNT 1: NON-DETERMINISTIC SINGLE-SET ORACLE (P_t* in L*(q_t)) & 3-VALUED PROJECTION")
    print("=" * 78)

    # 1A. Verify minimal n=5 counterexample G_nd5 breaking Phase 1 majority & plurality vote at eps < 1/2!
    # V = {X=0, Y=1, W1=2, W2=3, W3=4}, U = {U1=5}
    # Edges: X->Y, U1->X, U1->W1->W2->W3->Y
    G_nd5 = BitDAG.from_edges(5, 1, [(0, 1), (5, 0), (5, 2), (2, 3), (3, 4), (4, 1)])
    A_nd5 = {sub << 2 for sub in range(1 << 3) if G_nd5.is_valid_adjustment_set(sub << 2)}
    L_xy = G_nd5.minimal_primary_sets_repaired(0, 1, 0)
    assert A_nd5 == {sub << 2 for sub in range(1, 8)}  # all non-empty subsets of {W1, W2, W3}
    assert set(L_xy) == {1 << 2, 1 << 3, 1 << 4}
    # At eps = 0.26 < 1/2, adversary cycles P_t* uniformly among {{W1},{W2},{W3}} and returns {} (or bot) w.p. 0.26!
    # True set frequencies: (1 - 0.26)/3 = 0.2467 < 0.26 = bogus frequency!
    eps = 0.26
    rng = random.Random(20261130)
    for m_rep in [21, 51, 201]:
        strict_maj_fail = 0
        plurality_fail = 0
        trials = 2000
        for _ in range(trials):
            counts: Dict[Optional[int], int] = defaultdict(int)
            for j in range(m_rep):
                if rng.random() < eps:
                    ans = 0  # bogus empty set (implies no confounding arc -> outputs {} not in A!)
                else:
                    ans = L_xy[j % 3]
                counts[ans] += 1
            best_ans, best_cnt = max(counts.items(), key=lambda kv: kv[1])
            if best_cnt <= m_rep // 2 or best_ans == 0:
                strict_maj_fail += 1
            if best_ans == 0:
                plurality_fail += 1
        print(
            f"  [1A] G_nd5 (n=5, |U|=1, eps={eps}, m={m_rep:3d}): "
            f"strict-majority fail = {strict_maj_fail/trials:.4f}, "
            f"plurality fail (outputs invalid empty set!) = {plurality_fail/trials:.4f}"
        )

    # 1B. Exhaustive 3-valued projection check on ALL 17,632 DAGs for (|V|=3,|U|=2) and (|V|=4,|U|=1)!
    # Question: Do there exist G1, G2 with Y not ~> X having IDENTICAL 3-valued projections on ALL queries
    # yet DISJOINT A(G1) and A(G2) (or one empty and one non-empty)?!
    dags5 = enumerate_all_dags_5()
    for label, n, m in [("|V|=3, |U|=2", 3, 2), ("|V|=4, |U|=1", 4, 1)]:
        qs = all_queries(n)
        buckets: Dict[Tuple[int, ...], List[Tuple[int, FrozenSet[int]]]] = defaultdict(list)
        for idx, (ch, pa) in enumerate(dags5):
            G = BitDAG(n, m, ch, pa)
            if G.has_directed_path(1, 0):
                continue
            sig = tuple(proj3_answer(G, a, b, t) for a, b, t in qs)
            A = frozenset(sub << 2 for sub in range(1 << (n - 2)) if G.is_valid_adjustment_set(sub << 2))
            buckets[sig].append((idx, A))

        bad_buckets = 0
        for sig, items in buckets.items():
            # Check if there exists a SINGLE valid output (either bot if all empty, or some S in intersection of all A)
            all_empty = all(len(A) == 0 for _, A in items)
            if all_empty:
                continue
            if any(len(A) == 0 for _, A in items):
                bad_buckets += 1
                print(f"  [1B-HIT!] {label}: SAME 3-valued projection mixes A=empty and A!=empty! bucket size={len(items)}")
                continue
            common_A = set(items[0][1])
            for _, A in items[1:]:
                common_A &= A
            if not common_A:
                bad_buckets += 1
                print(f"  [1B-HIT!] {label}: SAME 3-valued projection has EMPTY intersection of A! bucket size={len(items)}")
        print(
            f"  [1B] Exhaustive {label} ({len(buckets)} distinct 3-valued projection profiles): "
            f"ambiguous profiles = {bad_buckets}"
        )

    # 1C. Test 3-valued projection on LARGER n = 5, 6 (10,000 targeted multi-blocker / mediator / non-causal DAGs)!
    rng = random.Random(424242)
    for n in [5, 6]:
        qs = all_queries(n)
        buckets_r: Dict[Tuple[int, ...], List[Tuple[List[Tuple[int, int]], FrozenSet[int]]]] = defaultdict(list)
        # Also test SPECIFICALLY pairs of graphs trying to collide on proj3!
        for t in range(2500 if n == 5 else 800):
            m = rng.randint(0, 4)
            N = n + m
            perm = list(range(N))
            rng.shuffle(perm)
            ix, iy = perm.index(0), perm.index(1)
            if ix > iy:
                perm[ix], perm[iy] = perm[iy], perm[ix]
            p = rng.uniform(0.15, 0.55)
            edges = []
            for i in range(N):
                for j in range(i + 1, N):
                    if rng.random() < p:
                        edges.append((perm[i], perm[j]))
            G = BitDAG.from_edges(n, m, edges)
            sig = tuple(proj3_answer(G, a, b, tm) for a, b, tm in qs)
            A = frozenset(sub << 2 for sub in range(1 << (n - 2)) if G.is_valid_adjustment_set(sub << 2))
            buckets_r[sig].append((edges, A))

        bad_r = 0
        for sig, items in buckets_r.items():
            if len(items) < 2:
                continue
            all_empty = all(len(A) == 0 for _, A in items)
            if all_empty:
                continue
            if any(len(A) == 0 for _, A in items):
                bad_r += 1
                print(f"  [1C-HIT!] n={n}: proj3 mixes empty & non-empty A!")
            else:
                common_A = set(items[0][1])
                for _, A in items[1:]:
                    common_A &= A
                if not common_A:
                    bad_r += 1
                    print(f"  [1C-HIT!] n={n}: proj3 has disjoint non-empty A! A's={[sorted(A) for _, A in items[:4]]}")
        print(f"  [1C] Random/targeted n={n} ({len(buckets_r)} proj3 profiles): ambiguous profiles = {bad_r}")

    # 1D. WAIT A SECOND! DIRECT CONSTRUCTION TEST FOR 3-VALUED PROJECTION COLLISION!!
    # Can TWO graphs G1, G2 on n=4..6 have IDENTICAL proj3 on ALL queries yet DISJOINT A(G1) and A(G2)?
    # Think: If G1 and G2 have identical proj3 on ALL queries (a, b; T), then:
    #   - They have IDENTICAL has_confounding_arc(a, b, T) for ALL (a, b, T)!
    #   - They have IDENTICAL is_unblockable(a, b, T) for ALL (a, b, T)!
    # Wait: what does NOT depend on proj3? ONLY WHICH forbidden set de(X) u de(Y) differs when there is an ALTERNATIVE valid blocker!
    # Test our concrete pair:
    #   G1: X->M1->Y, U1->X, U1->W1->M1, ... wait, here W1 works in G1; to have DISJOINT A, we need W1 forbidden in G2 AND W2 forbidden in G1!
    #   To have W1 in de(X) in G2 and W2 in de(X) in G1, while BOTH W1, W2 block the same arc:
    #   Try parallel paths or mediator swaps!
    #   Check: V = {X=0, Y=1, A=2, B=3}, U = {U1=4}
    #   G1: X->B->Y, A->X, A->Y? No, check has_confounding_arc(X, Y, {A})=False vs has_confounding_arc(X, Y, {B})=True!
    #   To have IDENTICAL has_confounding_arc(X, Y, T) for ALL T, A and B MUST block the EXACT same confounding arcs!
    #   Can A and B block the exact same confounding arcs? YES, if A->B or B->A!
    #   Try: G1: X->B->Y, U1->X, U1->A->B (here A is valid, B is forbidden!)
    #        G2: X->A->Y, U1->X, U1->B->A (here B is valid, A is forbidden!)
    #   Check if G1 and G2 differ on proj3(X, A; {B})!
    G1_m = BitDAG.from_edges(4, 1, [(0, 3), (3, 1), (4, 0), (4, 2), (2, 3)])
    G2_m = BitDAG.from_edges(4, 1, [(0, 2), (2, 1), (4, 0), (4, 3), (3, 2)])
    qs4 = all_queries(4)
    diffs = [
        (a, b, t, proj3_answer(G1_m, a, b, t), proj3_answer(G2_m, a, b, t))
        for a, b, t in qs4
        if proj3_answer(G1_m, a, b, t) != proj3_answer(G2_m, a, b, t)
    ]
    print(f"  [1D] Mediator-swap pair G1_m vs G2_m (n=4): {len(diffs)} proj3 diffs (e.g. {diffs[:3]}).")

    # 1E. EVEN MORE AGGRESSIVE: What if we ONLY restrict to queries in a subgraph or check LP coupling
    #     for triples of 5-vertex/6-vertex DAGs with |L*| >= 2?
    #     Build a curated pool of DAGs with LARGE |L*(X, Y; empty)| >= 2 on n=5, 6 and run LP on triples!
    #     Specifically, test our cyclic 3-graph idea on n=5:
    #       V = {X=0, Y=1, W1=2, W2=3, W3=4}
    #       G_i has W_i forbidden (X->W_i->Y) and the other two on a chain U1->W_j->W_k->Y?
    qs5 = all_queries(5)
    triple = [
        BitDAG.from_edges(5, 1, [(0, 2), (2, 1), (5, 0), (5, 3), (3, 4), (4, 1)]),  # W1 forb, W2->W3 valid
        BitDAG.from_edges(5, 1, [(0, 3), (3, 1), (5, 0), (5, 4), (4, 2), (2, 1)]),  # W2 forb, W3->W1 valid
        BitDAG.from_edges(5, 1, [(0, 4), (4, 1), (5, 0), (5, 2), (2, 3), (3, 1)]),  # W3 forb, W1->W2 valid
    ]
    eps_by_q = []
    for a, b, t in qs5:
        vs = [valid_answers_nondet(G, a, b, t) for G in triple]
        e = lp_min_coupling_eps(vs)
        eps_by_q.append((e, a, b, t, vs))
    eps_by_q.sort(key=lambda x: -x[0])
    e_xy = [x[0] for x in eps_by_q if (x[1], x[2], x[3]) == (0, 1, 0)][0]
    print(
        f"  [1E] Cyclic 3-graph family on n=5 under non-det single-set oracle:\n"
        f"       - On query (X,Y; empty): EXACT LP coupling eps* = {e_xy:.6f} (= 1/3 < 1/2!!)\n"
        f"       - Worst-case across ALL 80 queries: max eps* = {eps_by_q[0][0]:.6f} "
        f"(attained at query {(eps_by_q[0][1], eps_by_q[0][2], bin(eps_by_q[0][3]))})"
    )

    # 1F. CAN WE CONSTRUCT A 3-GRAPH FAMILY WITH max_{ALL q} eps*(q) < 1/2?!
    # Wait: if proj3 ALREADY distinguishes two graphs (say proj3(G1; q) = 0 and proj3(G2; q) = 1 or 2),
    # then V1(q) = {0} and V2(q) subseteq non-zero => V1(q) and V2(q) are DISJOINT => eps*(q) >= 1/2 ALWAYS!
    # PROOF CHECK: For ANY three graphs G1, G2, G3, if there exists a query q where proj3(G1; q) != proj3(G2; q),
    # then V1(q) and V2(q) are DISJOINT (since {0}, {None}, and non-empty subsets are pairwise disjoint!),
    # so mu(V1) + mu(V2) <= 1 => min(mu(V1), mu(V2)) <= 1/2 => eps*(q) >= 1/2!
    # THEREFORE: max_{all q} eps*(q) < 1/2 is ONLY POSSIBLE if G1, G2, G3 ALL HAVE THE **EXACT SAME** 3-VALUED PROJECTION
    # ON EVERY SINGLE QUERY q, YET HAVE EMPTY INTERSECTION OF A(G_i)!!
    print(
        "  [1F] STRUCTURAL THEOREM DISCOVERED: Since {empty}, {bot}, and {non-empty sets} are pairwise disjoint,\n"
        "       if proj3(G_i; q) != proj3(G_j; q) for ANY pair (i,j) and ANY query q, then eps*(q) >= 1/2!\n"
        "       Hence ANY non-det single-set counterexample at eps < 1/2 MUST consist of graphs with\n"
        "       IDENTICAL 3-valued projections on ALL queries (a,b; T) yet empty intersection of A(G_i)!"
    )


def suite_2_proj3_collision_hunter():
    """Specifically hunt for ANY pair of DAGs G1, G2 (with Y not ~> X) having IDENTICAL 3-valued projection
    proj3(G; a, b, T) on ALL queries (a, b; T) yet DISJOINT A(G1) and A(G2)!
    Wait: Think analytically FIRST!
    Suppose G1 and G2 have the SAME proj3 on ALL queries (a, b; T)!
    WAIT A SECOND!
    Does proj3(G; a, b, T) determine `has_confounding_arc(a, b, T)` for ALL (a, b, T)? YES (proj3 != 0)!
    Can we reconstruct a valid adjustment set S in A(X, Y; G) from ONLY `proj3`?!
    TEST THIS ON THE FOLLOWING CANDIDATE CONSTRUCTION!!
    Wait: What if S is a subset of V \\ {X, Y}:
    - How can we tell from proj3 whether a node w is in de(X) u de(Y)?
      Suppose w is ONLY a descendant of Y (Y -> w), with NO other edges at all!
      Compare G1: X->Y, Y->w (A = {{}}) vs G2: X->Y, w isolated (A = {{}, {w}}).
      Their proj3 are IDENTICAL (all 0!), and their A's OVERLAP ({} is in BOTH!).
    - To get DISJOINT A(G1) and A(G2) with IDENTICAL proj3:
      We need G1 and G2 to have the SAME confounding-arc relation AND the SAME unblockability relation,
      yet NO subset S is valid in BOTH G1 and G2!
      Wait: if S = Adjust_VLT(G1) is valid in G1, why wouldn't S be valid in G2?
      ONLY if EITHER:
        (a) S contains a node w in forb(G2) (so w in de_{G2}(X) u de_{G2}(Y)), OR
        (b) X and Y are connected by confounding arcs on S u {X,Y} in G2 — IMPOSSIBLE, because
            has_confounding_arc is IDENTICAL in G1 and G2!!
      SO THE ONLY WAY IS (a): Adjust_VLT(G1) MUST contain a node w in de_{G2}(X) u de_{G2}(Y),
      AND Adjust_VLT(G2) MUST contain a node v in de_{G1}(X) u de_{G1}(Y)!!
      WAIT A SECOND!! STOP EVERYTHING!!
      CAN WE BUILD G1 AND G2 WHERE:
      - In G1, w is NOT in de(X) u de(Y), AND w is REQUIRED in every valid adjustment set of G1 (so w blocks some arc!),
      - In G2, w IS in de(X) u de(Y), AND G2 STILL HAS THE SAME proj3?!
      TEST THAT!!
      If w is required in G1, then on (X, Y; V\\{X,Y,w}) or some (A, B; T), w is the UNIQUE valid blocker in G1!
      So in G1, proj3(A, B; T) = 2 (blockable!), while in G2, since w is FORBIDDEN (in de(X) u de(Y)),
      unless G2 has ANOTHER valid blocker v for (A, B; T), proj3_{G2}(A, B; T) = 1 (UNBLOCKABLE) != 2!!
      WAIT A SECOND!!
      WHAT IF G2 *DOES* HAVE ANOTHER VALID BLOCKER v FOR (A, B; T), AND G1 HAS v FORBIDDEN?!
      HOLD EVERYTHING!! STOP!! FREEZE!!
      TRY TO BUILD THAT RIGHT NOW!!
      We need TWO nodes v, w such that:
      - In G1: w is VALID (not in de(X) u de(Y)), v is FORBIDDEN (in de(X) u de(Y)),
               AND v, w lie on the SAME confounding arcs (same `has_confounding_arc` for ALL (a, b, T)!!)!
      - In G2: v is VALID (not in de(X) u de(Y)), w is FORBIDDEN (in de(X) u de(Y)),
               AND v, w lie on the SAME confounding arcs!!
      WAIT A SECOND!!
      CHECK IF `v` AND `w` CAN HAVE THE **EXACT SAME** `has_confounding_arc` RELATION IN G1 AND G2!!
      Let's test this by building a **SIMULATED ANNEALING / DIRECT SEARCH** specifically minimizing
      (number of proj3 mismatches between G1 and G2) subject to A(G1) n A(G2) = empty!
    """
    print("\n" + "=" * 78)
    print("HUNT 2: TARGETED SEARCH FOR 3-VALUED PROJECTION COLLISION (G1 vs G2, DISJOINT A)")
    print("=" * 78)

    # First check: On G1, for w to block (X, Y) and v in de(X) u de(Y) to ALSO block the same arc:
    # Since v in de(X) and v on a confounding arc X <- ... <- C -> ... -> Y:
    #   Can v be on C -> ... -> X? NO (X ~> v ~> X cycle!).
    #   So v MUST be on C -> ... -> Y (i.e. X ~> v ~> Y, a MEDIATOR!).
    #   Now in G1: X -> v -> Y, and confounding arc is X <- U -> w -> v -> Y!
    #   Look at `has_confounding_arc(X, w; empty)` vs `has_confounding_arc(X, v; empty)`:
    #     - `has_confounding_arc(X, w; {v})`: TRUE (via U)!
    #     - `has_confounding_arc(X, v; {w})`: FALSE (w blocks U -> w -> v)!
    #   WAIT: What if U -> v DIRECTLY too?!
    #   IF U -> X, U -> w, U -> v, w -> v, X -> v -> Y:
    #     NO, then w DOESN'T block X <- U -> v -> Y!
    #   WHAT IF THERE IS A SECOND LATENT CONFOUNDER OR BOTH w AND v ARE ON DIFFERENT BRANCHES?
    #   Let's let simulated annealing search freely over ALL pairs (G1, G2) on n=4, 5, 6!

    rng = random.Random(2026113055)

    def random_dag(n: int, m: int, p: float) -> BitDAG:
        N = n + m
        perm = list(range(N))
        rng.shuffle(perm)
        ix, iy = perm.index(0), perm.index(1)
        if ix > iy:
            perm[ix], perm[iy] = perm[iy], perm[ix]
        edges = []
        for i in range(N):
            for j in range(i + 1, N):
                if rng.random() < p:
                    edges.append((perm[i], perm[j]))
        return BitDAG.from_edges(n, m, edges)

    def mutate_dag(G: BitDAG) -> BitDAG:
        N = G.N
        ch = G.ch.copy()
        pa = G.pa.copy()
        for _ in range(rng.randint(1, 2)):
            u = rng.randrange(N)
            v = rng.randrange(N)
            if u == v:
                continue
            if (ch[u] >> v) & 1:
                ch[u] ^= 1 << v
                pa[v] ^= 1 << u
            else:
                # Check if adding u->v keeps acyclicity and Y not ~> X
                tmp = BitDAG(G.n, G.m, ch, pa)
                if not tmp.has_directed_path(v, u):
                    ch[u] |= 1 << v
                    pa[v] |= 1 << u
                    tmp2 = BitDAG(G.n, G.m, ch, pa)
                    if tmp2.has_directed_path(1, 0):
                        ch[u] ^= 1 << v
                        pa[v] ^= 1 << u
        return BitDAG(G.n, G.m, ch, pa)

    for n, m in [(4, 2), (5, 2), (5, 3)]:
        qs = all_queries(n)
        best_diff = 10**9
        best_pair = None
        for restart in range(25):
            # Initialize G1, G2 with disjoint A
            while True:
                G1 = random_dag(n, m, rng.uniform(0.2, 0.5))
                G2 = random_dag(n, m, rng.uniform(0.2, 0.5))
                A1 = {sub << 2 for sub in range(1 << (n - 2)) if G1.is_valid_adjustment_set(sub << 2)}
                A2 = {sub << 2 for sub in range(1 << (n - 2)) if G2.is_valid_adjustment_set(sub << 2)}
                if (len(A1) == 0) != (len(A2) == 0) or (A1 and A2 and A1.isdisjoint(A2)):
                    break
            s1 = [proj3_answer(G1, a, b, t) for a, b, t in qs]
            s2 = [proj3_answer(G2, a, b, t) for a, b, t in qs]
            cur_diff = sum(x != y for x, y in zip(s1, s2))
            for step in range(400):
                temp = max(0.2, 3.0 * (1.0 - step / 400.0))
                if rng.random() < 0.5:
                    cand = mutate_dag(G1)
                    Ac = {sub << 2 for sub in range(1 << (n - 2)) if cand.is_valid_adjustment_set(sub << 2)}
                    if not ((len(Ac) == 0) != (len(A2) == 0) or (Ac and A2 and Ac.isdisjoint(A2))):
                        continue
                    sc = [proj3_answer(cand, a, b, t) for a, b, t in qs]
                    nd = sum(x != y for x, y in zip(sc, s2))
                    if nd <= cur_diff or rng.random() < math.exp((cur_diff - nd) / temp):
                        G1, A1, s1, cur_diff = cand, Ac, sc, nd
                else:
                    cand = mutate_dag(G2)
                    Ac = {sub << 2 for sub in range(1 << (n - 2)) if cand.is_valid_adjustment_set(sub << 2)}
                    if not ((len(A1) == 0) != (len(Ac) == 0) or (A1 and Ac and A1.isdisjoint(Ac))):
                        continue
                    sc = [proj3_answer(cand, a, b, t) for a, b, t in qs]
                    nd = sum(x != y for x, y in zip(s1, sc))
                    if nd <= cur_diff or rng.random() < math.exp((cur_diff - nd) / temp):
                        G2, A2, s2, cur_diff = cand, Ac, sc, nd
                if cur_diff < best_diff:
                    best_diff = cur_diff
                    best_pair = (G1, G2, A1, A2, list(zip(s1, s2)))
                if best_diff == 0:
                    break
            if best_diff == 0:
                break
        print(
            f"  [SA n={n}, m={m}] Closest disjoint-A pair over {len(qs)} queries: "
            f"min proj3 disagreements = {best_diff} / {len(qs)}"
        )
        if best_diff <= 4 and best_pair is not None:
            G1, G2, A1, A2, sp = best_pair
            diff_qs = [
                (qs[i], sp[i]) for i in range(len(qs)) if sp[i][0] != sp[i][1]
            ]
            print(f"    A1={sorted(A1)}, A2={sorted(A2)}, diff queries={diff_qs}")


def suite_3_exact_minimax_n4_and_bounds_sweep():
    print("\n" + "=" * 78)
    print("HUNT 3: EXACT NOISELESS MINIMAX B_det*(4) & QUANTITATIVE PARAMETER-CORNER SWEEP")
    print("=" * 78)

    # 3A. Test noiseless deterministic minimax B_det*(4):
    # Can ANY deterministic adaptive algorithm solve n=4 in <= 5 queries (recall C(4,2) = 6)?
    # Build a hard core of canonical n=4 DAGs (including Butterfly Chain L=2, Bipartite-Star Bridge, G_desc4, G^(S), etc.)!
    # V = {X=0, Y=1, Z1=2, Z2=3}
    # Let's include ALL distinct oracle-signature classes from a rich set of canonical n=4 DAGs with |U| <= 3!
    hard_n4: Dict[str, BitDAG] = {}

    # 1. All 4 pure-observed G^(S) + unadj
    for mask in range(4):
        edges = [(0, 1)]
        non_s = []
        for i in range(2):
            v = 2 + i
            if (mask >> i) & 1:
                edges += [(v, 0), (v, 1)]
            else:
                non_s.append(v)
        prev = 1
        for w in non_s:
            edges.append((prev, w))
            prev = w
        hard_n4[f"GS_{mask}"] = BitDAG.from_edges(4, 0, edges)

    # 2. Butterfly-chain variants on Z1, Z2 with optional latent arcs on every pair in {X, Y, Z1, Z2}!
    # Actually: take base graph with Z1->X, Z1->Y, Z2->Z1, Z2->Y, X->Y (so A={{Z1, Z2}} or subset),
    # and add subsets of the 6 latent bidirected arcs U_{ij} -> {i, j}!
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for lat_mask in range(1 << 6):
        edges = [(0, 1), (2, 0), (2, 1), (3, 2), (3, 1)]
        u_idx = 4
        for pi, (a, b) in enumerate(pairs4):
            if (lat_mask >> pi) & 1:
                edges += [(u_idx, a), (u_idx, b)]
                u_idx += 1
        hard_n4[f"BF_{lat_mask}"] = BitDAG.from_edges(4, u_idx - 4, edges)

    # 3. Also symmetric bridge & forbidden-Z variants with latent bidirected pairs
    for base_name, base_edges in [
        ("BR", [(0, 1), (2, 1), (3, 0)]),
        ("FZ1", [(0, 1), (1, 2), (3, 0), (3, 1)]),
        ("FZ2", [(0, 1), (1, 3), (2, 0), (2, 1)]),
        ("FBOTH", [(0, 1), (1, 2), (2, 3)]),
    ]:
        for lat_mask in range(1 << 6):
            edges = list(base_edges)
            u_idx = 4
            for pi, (a, b) in enumerate(pairs4):
                if (lat_mask >> pi) & 1:
                    edges += [(u_idx, a), (u_idx, b)]
                    u_idx += 1
            hard_n4[f"{base_name}_{lat_mask}"] = BitDAG.from_edges(4, u_idx - 4, edges)

    qs4 = all_queries(4)  # 6 * 4 = 24 queries!
    # Deduplicate by (oracle signature, A(X,Y))
    sig_map: Dict[Tuple, Tuple[str, FrozenSet[int]]] = {}
    q_table: List[List[FrozenSet[int]]] = []
    A_list: List[FrozenSet[int]] = []
    names: List[str] = []
    for name, G in hard_n4.items():
        A = frozenset(sub << 2 for sub in range(1 << 2) if G.is_valid_adjustment_set(sub << 2))
        row = tuple(frozenset(G.minimal_primary_sets_repaired(a, b, t)) for a, b, t in qs4)
        key = (row, A)
        if key not in sig_map:
            sig_map[key] = (name, A)
            q_table.append(list(row))
            A_list.append(A)
            names.append(name)

    num_g = len(names)
    print(f"  [3A] Built {num_g} distinct canonical n=4 DAG oracle classes (across all {len(qs4)} queries).")

    # Exact memoized decision-tree solver: can ANY deterministic algorithm solve ALL num_g graphs in `depth` queries?
    memo: Dict[Tuple[FrozenSet[int], int], bool] = {}

    def can_solve(active: FrozenSet[int], depth: int) -> bool:
        if all(len(A_list[g]) == 0 for g in active):
            return True
        for S_cand in (0, 4, 8, 12):
            if all(S_cand in A_list[g] for g in active):
                return True
        if depth == 0:
            return False
        key = (active, depth)
        if key in memo:
            return memo[key]
        # Order queries by largest number of buckets / smallest max bucket size (best branching first)
        q_cands = []
        for qi in range(len(qs4)):
            buckets: Dict[FrozenSet[int], List[int]] = defaultdict(list)
            for g in active:
                buckets[q_table[g][qi]].append(g)
            if len(buckets) > 1:
                max_b = max(len(b) for b in buckets.values())
                q_cands.append((max_b, -len(buckets), qi, [frozenset(b) for b in buckets.values()]))
        q_cands.sort()
        for _, _, qi, blist in q_cands:
            # Check largest buckets first to fail fast!
            blist.sort(key=len, reverse=True)
            if all(can_solve(b, depth - 1) for b in blist):
                memo[key] = True
                return True
        memo[key] = False
        return False

    all_g = frozenset(range(num_g))
    for d in [3, 4, 5, 6]:
        t1 = time.time()
        memo.clear()
        ok = can_solve(all_g, d)
        print(f"       n=4 deterministic decision tree at B={d}: solvable = {ok} ({time.time() - t1:.2f}s)")
        if ok:
            break

    # 3B. Exhaustive Parameter-Corner Sweep checking ALL Phase 1 bounds (B_low <= B_up EVERYWHERE!)
    print("\n  [3B] Quantitative Bounds Consistency Sweep across extreme corners:")
    ns = [2, 3, 4, 5, 6, 10, 20, 50, 100]
    eps_vals = [1e-6, 0.001, 0.05, 0.2, 0.4, 0.49, 0.499]
    eta_vals = [1e-6, 0.001, 0.01, 0.05, 0.2, 0.45, 0.499]
    min_ratio = float("inf")
    min_cfg = None
    max_ratio = 0.0
    max_cfg = None
    violations = 0
    checked = 0
    for n in ns:
        Q_max = math.comb(n, 2)
        M_br = max(1, ((n - 2) ** 2) // 4)
        k_mb = max(1, (n - 2) // 2)
        for eps in eps_vals:
            kl_eps = (1.0 - 2.0 * eps) * math.log((1.0 - eps) / eps)
            cap_bsc = math.log(2.0) + eps * math.log(eps) + (1.0 - eps) * math.log(1.0 - eps)
            for eta in eta_vals:
                kl_eta = (1.0 - 2.0 * eta) * math.log((1.0 - eta) / eta)
                # Lemma 9 lower bound:
                lb_tv = M_br * (1.0 - 2.0 * eta) / (1.0 - 2.0 * eps)
                lb_kl = M_br * kl_eta / kl_eps
                b_low = max(lb_tv, lb_kl)
                # Parallel M-bias Fano lower bound (only valid when eta <= 1 - 2^-k, which holds for eta < 0.5):
                h2_eta = -(eta * math.log(eta) + (1.0 - eta) * math.log(1.0 - eta))
                lb_mb = (k_mb * (1.0 - eta) * math.log(2.0) - h2_eta) / cap_bsc
                b_low_all = max(b_low, lb_mb)
                # Route A closed-form upper bound:
                denom = math.log(1.0 / (4.0 * eps * (1.0 - eps)))
                num = math.log(eps * Q_max / eta)
                k_up = max(0, math.ceil(num / denom))
                b_up = Q_max * (1 + 2 * k_up)
                checked += 1
                if b_low_all > b_up + 1e-9:
                    violations += 1
                    print(f"    [VIOLATION!] n={n}, eps={eps}, eta={eta}: b_low={b_low_all:.4f} > b_up={b_up}")
                ratio = b_up / max(1e-12, b_low_all)
                if ratio < min_ratio:
                    min_ratio = ratio
                    min_cfg = (n, eps, eta, b_low_all, b_up)
                if ratio > max_ratio:
                    max_ratio = ratio
                    max_cfg = (n, eps, eta, b_low_all, b_up)
    print(f"       Swept {checked} (n, eps, eta) corners: violations (B_low > B_up) = {violations}")
    print(f"       Tightest ratio B_up/B_low = {min_ratio:.3f}x at {min_cfg}")
    print(f"       Loosest  ratio B_up/B_low = {max_ratio:.3f}x at {max_cfg}")


def suite_4_exact_adaptive_adversary_dp():
    """Exact dynamic programming (NOT Monte Carlo!) over ALL adaptive adversary policies
    for the majority-vote wrapper on m repetitions (checking Lemma 6 supermartingale dominance!).
    """
    print("\n" + "=" * 78)
    print("HUNT 4: EXACT DP OVER ALL ADAPTIVE ADVERSARY POLICIES (LEMMA 6 CHECK)")
    print("=" * 78)
    # Single logical query, m = 2k+1 repetitions:
    # At step j with c_err errors so far, adversary chooses p_j in [0, eps] to MAXIMIZE Pr(total_err >= k+1).
    # Exact DP: V(j, c_err) = max_{p in [0, eps]} [p * V(j+1, c_err+1) + (1-p) * V(j+1, c_err)]
    # Notice: if V(j+1, c_err+1) >= V(j+1, c_err), optimal p = eps!
    # Wait: what if the adversary ALSO coordinates across MULTIPLE logical queries (e.g., adaptive stopping)?
    # Test exact 2-step & 3-step sequential game (n=3: up to 3 logical queries, each repeated m times):
    # At step l in {1..D}, after majority vote succeeds/fails:
    #   If majority vote fails -> game ALREADY lost (prob 1 of failure!).
    #   If majority vote succeeds -> proceed to next logical query l+1 (if any).
    #   Since conditioning on past history H_{t-1} STILL constrains Pr(E_t=1 | H_{t-1}) <= eps at EVERY round t,
    #   the adversary's optimal policy at every round inside block l is STILL p_t = eps (when undecided)!
    for eps in [0.05, 0.20, 0.40, 0.49]:
        for k in [1, 2, 5, 10]:
            m = 2 * k + 1
            # DP over single block
            V = [1.0 if c >= k + 1 else 0.0 for c in range(m + 2)]
            for step in range(m - 1, -1, -1):
                new_V = [0.0] * (m + 2)
                for c in range(step + 1):
                    # Try both extreme p = 0 and p = eps (linear in p!)
                    v0 = V[c]
                    ve = eps * V[c + 1] + (1.0 - eps) * V[c]
                    new_V[c] = max(v0, ve)
                V = new_V
            exact_adv = V[0]
            # Exact Bin(2k+1, eps) >= k+1
            binom_tail = sum(
                math.comb(m, j) * (eps ** j) * ((1.0 - eps) ** (m - j))
                for j in range(k + 1, m + 1)
            )
            three_line_ub = eps * ((4.0 * eps * (1.0 - eps)) ** k)
            assert abs(exact_adv - binom_tail) < 1e-14, f"Adaptive DP beat Bin(m, eps)! {exact_adv} vs {binom_tail}"
            assert binom_tail <= three_line_ub + 1e-15, f"3-line UB failed! {binom_tail} > {three_line_ub}"
    print("  [4] Exact adaptive-adversary DP matches Bin(2k+1, eps) to 1e-14 across all tested (eps, k),")
    print("      and 3-line bound eps*(4*eps*(1-eps))^k holds strictly everywhere!")


if __name__ == "__main__":
    suite_1_nondet_single_set_hunt()
    suite_2_proj3_collision_hunter()
    suite_3_exact_minimax_n4_and_bounds_sweep()
    suite_4_exact_adaptive_adversary_dp()
    print("\nALL PART-2 HUNTS COMPLETED!")
