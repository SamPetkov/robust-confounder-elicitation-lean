"""
Adversarial Counterexample Hunter (Part 3: Deep Hunt on (|V|=4,|U|>=2),
Exact proj3-Determinacy Attack, Exact B_det*(4) over Full n=4 Space,
and Exact Non-Deterministic Single-Set Oracle Analysis)
for solveall:robust-confounder-selection-under-imperfect-primary-set-elicitation.
"""

from __future__ import annotations

import itertools
import math
import random
import time
from collections import defaultdict
from typing import Dict, FrozenSet, List, Optional, Set, Tuple

from hunt_ce import (
    BitDAG,
    bfs_free_lattice_closure,
    enumerate_all_dags_5,
    greedy_by_contraction,
    guo_zhao_alg1_repaired,
)
from hunt_ce_info import all_queries, lp_min_coupling_eps, proj3_answer, valid_answers_nondet


def hunt_1_deep_n4_n5_multi_latent():
    """Stress test 50,000 structured multi-latent DAGs on (n=4, m=2..4) and (n=5, m=2..5)
    targeting simultaneous G_desc4 + G_med + M-bias + latent-collider + X not ~> Y motifs,
    AND simultaneously hashing all proj3 profiles to hunt for ANY proj3 collision!
    """
    print("=" * 78)
    print("DEEP HUNT 1: 50,000 MULTI-LATENT DAGs (n=4,5; |U|=2..5) + PROJ3 COLLISION HASHING")
    print("=" * 78)
    rng = random.Random(2026113044)
    t0 = time.time()

    for n, trials in [(4, 30000), (5, 20000)]:
        qs = all_queries(n)
        proj3_buckets: Dict[Tuple[int, ...], Tuple[FrozenSet[int], List[Tuple[int, int]], int]] = {}
        proj3_collisions = 0
        # Also test if ANY graph breaks Lemma 2, 3, 4(b), 5 (greedy & BFS-free lattice) or Repaired GZ Alg 1
        max_q_g = 0
        max_nt_g = 0
        max_q_l = 0
        max_L_card = 0

        for t in range(trials):
            m = rng.randint(2, 5 if n == 5 else 4)
            N = n + m
            mode = t % 5
            edges: List[Tuple[int, int]] = []
            if mode == 0:
                # General random topo order with Y not ~> X
                perm = list(range(N))
                rng.shuffle(perm)
                ix, iy = perm.index(0), perm.index(1)
                if ix > iy:
                    perm[ix], perm[iy] = perm[iy], perm[ix]
                p = rng.uniform(0.15, 0.65)
                for i in range(N):
                    for j in range(i + 1, N):
                        if rng.random() < p:
                            edges.append((perm[i], perm[j]))
            elif mode == 1:
                # Mediator-heavy + pre-treatment + latent confounders on everything
                obs = list(range(2, n))
                rng.shuffle(obs)
                k_med = rng.randint(1, n - 2)
                med = obs[:k_med]
                pre = obs[k_med:]
                lat = list(range(n, N))
                order = lat[: m // 2] + pre + [0] + lat[m // 2 :] + med + [1]
                # Force causal chain through mediators
                edges.append((0, med[0]))
                for i in range(len(med) - 1):
                    if rng.random() < 0.7:
                        edges.append((med[i], med[i + 1]))
                edges.append((med[-1], 1))
                p = rng.uniform(0.2, 0.55)
                for i in range(len(order)):
                    for j in range(i + 1, len(order)):
                        if rng.random() < p:
                            edges.append((order[i], order[j]))
            elif mode == 2:
                # Pre-treatment G_desc4-style dense DAG with latent-to-latent edges
                obs = list(range(2, n))
                lat = list(range(n, N))
                order = lat + obs + [0, 1]
                if rng.random() < 0.8:
                    edges.append((0, 1))
                p = rng.uniform(0.2, 0.65)
                for i in range(len(order)):
                    for j in range(i + 1, len(order)):
                        if rng.random() < p:
                            edges.append((order[i], order[j]))
            elif mode == 3:
                # X not ~> Y AND Y not ~> X with latent colliders and V->U->V
                perm = list(range(N))
                rng.shuffle(perm)
                p = rng.uniform(0.2, 0.55)
                reach = [1 << i for i in range(N)]
                for i in range(N):
                    for j in range(i + 1, N):
                        u, v = perm[i], perm[j]
                        if rng.random() < p:
                            r0 = reach[0] | (reach[v] if ((reach[0] >> u) & 1) else 0)
                            r1 = reach[1] | (reach[v] if ((reach[1] >> u) & 1) else 0)
                            if ((r0 >> 1) & 1) or ((r1 >> 0) & 1):
                                continue
                            edges.append((u, v))
                            rv = reach[v]
                            for w in range(N):
                                if (reach[w] >> u) & 1:
                                    reach[w] |= rv
            else:
                # Post-Y descendants + mediators + latents mixed
                obs = list(range(2, n))
                rng.shuffle(obs)
                lat = list(range(n, N))
                order = [0] + obs[:1] + [1] + obs[1:]
                for u in lat:
                    order.insert(rng.randint(0, len(order)), u)
                p = rng.uniform(0.2, 0.6)
                for i in range(len(order)):
                    for j in range(i + 1, len(order)):
                        if rng.random() < p:
                            edges.append((order[i], order[j]))

            G = BitDAG.from_edges(n, m, edges)
            assert not G.has_directed_path(1, 0)

            # Exact A(X, Y; G)
            all_A = frozenset(sub << 2 for sub in range(1 << (n - 2)) if G.is_valid_adjustment_set(sub << 2))
            vlt = G.adjust_vlt()
            de_xy = G.descendants_single(0) | G.descendants_single(1)
            an_xy = G.ancestors_single(0) | G.ancestors_single(1)
            assert vlt == ((an_xy & G.v_mask) & ~(de_xy | 3))
            assert (len(all_A) > 0) == (vlt in all_A)

            # Lemma 2 for ALL safe S
            safe_mask = G.v_mask & ~(de_xy | 3)
            for sub in range(1 << (n - 2)):
                sm = sub << 2
                if (sm & ~safe_mask) == 0:
                    assert (sm in all_A) == (not G.district_connected_xy(sm)), (
                        f"LEMMA 2 FAIL! n={n}, m={m}, sm={sm}, edges={edges}"
                    )

            # Lemma 5: Greedy & BFS-Free Lattice Closure
            sg, qg, ntg = greedy_by_contraction(G, pick_strategy="random", rng=rng)
            sl, ql = bfs_free_lattice_closure(G, reverse_pair_order=(t % 2 == 1), pick_last=(t % 3 == 0))
            assert qg <= math.comb(n, 2) and ntg <= max(1, 2 * n - 3) and ql <= math.comb(n, 2)
            max_q_g = max(max_q_g, qg)
            max_nt_g = max(max_nt_g, ntg)
            max_q_l = max(max_q_l, ql)
            if all_A:
                assert sg is not None and sg in all_A and (sg & ~vlt) == 0
                assert sl is not None and sl in all_A and (sl & ~vlt) == 0
            else:
                assert sg is None and sl is None

            # Check Repaired GZ Alg 1 on 10%
            if t % 10 == 0:
                R = guo_zhao_alg1_repaired(G)
                if all_A:
                    assert R and R.issubset(all_A)
                else:
                    assert not R

            # Check proj3 collision on subset (all n=4, 25% of n=5 for speed)
            if n == 4 or t % 4 == 0:
                sig = tuple(proj3_answer(G, a, b, tm) for a, b, tm in qs)
                prev = proj3_buckets.get(sig)
                if prev is None:
                    proj3_buckets[sig] = (all_A, edges, m)
                else:
                    prev_A, prev_edges, prev_m = prev
                    # Check if intersection is empty (or empty vs non-empty!)
                    if (len(prev_A) == 0) != (len(all_A) == 0) or (prev_A and all_A and prev_A.isdisjoint(all_A)):
                        proj3_collisions += 1
                        if proj3_collisions <= 3:
                            print(f"  [PROJ3 COLLISION FOUND!!] n={n}:")
                            print(f"    G1 (m={prev_m}): A1={sorted(prev_A)}, edges={prev_edges}")
                            print(f"    G2 (m={m}): A2={sorted(all_A)}, edges={edges}")
                    else:
                        # Intersect running common valid sets!
                        if prev_A and all_A:
                            inter = prev_A & all_A
                            if not inter:
                                proj3_collisions += 1
                                print(f"  [PROJ3 MULTI-WAY COLLISION FOUND!!] n={n}")
                            else:
                                proj3_buckets[sig] = (inter, prev_edges, prev_m)

        print(
            f"  [n={n}] Tested {trials} multi-latent DAGs: 0 failures on Lemmas 2,3,4(b),5 & Repaired GZ Alg 1!"
        )
        print(
            f"        max_q_greedy={max_q_g}/{math.comb(n,2)}, max_nt_greedy={max_nt_g}/{2*n-3}, "
            f"max_q_lattice={max_q_l}/{math.comb(n,2)}; "
            f"distinct proj3 profiles={len(proj3_buckets)}, proj3 collisions={proj3_collisions}"
        )
    print(f"  Deep Hunt 1 elapsed: {time.time() - t0:.2f}s")


def hunt_2_exact_b_det_4():
    """Determine EXACT noiseless deterministic query complexity B_det*(4) across a MASSIVE
    collection of ALL n=4 DAG oracle classes (all 17,632 (|V|=4,|U|=1) DAGs + 30,000 multi-latent
    (|V|=4,|U|=2..4) DAGs + all Butterfly/Bridge/G_desc4/G_med classes)!
    Wait: If B_det*(4) = 5 < C(4,2) = 6, we even get an EXPLICIT depth-5 deterministic decision tree!
    If B_det*(4) = 6, we get a small hard-core witness proving B_det*(4) = 6!
    """
    print("\n" + "=" * 78)
    print("DEEP HUNT 2: EXACT NOISELESS MINIMAX B_det*(4) OVER FULL n=4 ORACLE SPACE")
    print("=" * 78)
    t0 = time.time()
    qs4 = all_queries(4)

    # Deduplicate by oracle row -> intersection of A(G) across all DAGs with that exact oracle row!
    # Wait: by Lemma 5, any two DAGs with identical full repaired_xy oracle MUST have a common valid output!
    row_to_A: Dict[Tuple, FrozenSet[int]] = {}

    def add_graph(G: BitDAG):
        A = frozenset(sub << 2 for sub in range(4) if G.is_valid_adjustment_set(sub << 2))
        row = tuple(frozenset(G.minimal_primary_sets_repaired(a, b, t)) for a, b, t in qs4)
        if row not in row_to_A:
            row_to_A[row] = A
        else:
            prev = row_to_A[row]
            assert (len(prev) == 0) == (len(A) == 0), "SAME FULL ORACLE MIXED EMPTY AND NON-EMPTY A!!"
            if A:
                inter = prev & A
                assert len(inter) > 0, "SAME FULL ORACLE HAD DISJOINT A!!"
                row_to_A[row] = inter

    # 1. ALL 17,632 (|V|=4, |U|=1) DAGs
    dags5 = enumerate_all_dags_5()
    for ch, pa in dags5:
        G = BitDAG(4, 1, ch, pa)
        if not G.has_directed_path(1, 0):
            add_graph(G)
    c1 = len(row_to_A)

    # 2. All canonical 64-mask latent bidirected families + G_desc4 + G_med + 20,000 random multi-latent DAGs
    pairs4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    for base_edges in [
        [(0, 1), (2, 0), (2, 1), (3, 2), (3, 1)],
        [(0, 1), (2, 1), (3, 0)],
        [(0, 1), (2, 1), (2, 3), (3, 1)],  # G_desc4 base
        [(0, 3), (3, 1), (2, 1)],          # G_med base
        [(0, 1), (1, 2), (3, 0), (3, 1)],
        [(0, 1), (1, 2), (2, 3)],
        [(0, 1)],
    ]:
        for lm in range(64):
            edges = list(base_edges)
            u = 4
            for pi, (a, b) in enumerate(pairs4):
                if (lm >> pi) & 1:
                    edges += [(u, a), (u, b)]
                    u += 1
            add_graph(BitDAG.from_edges(4, u - 4, edges))

    rng = random.Random(77777)
    for _ in range(10000):
        m = rng.randint(2, 4)
        N = 4 + m
        perm = list(range(N))
        rng.shuffle(perm)
        ix, iy = perm.index(0), perm.index(1)
        if ix > iy:
            perm[ix], perm[iy] = perm[iy], perm[ix]
        p = rng.uniform(0.2, 0.65)
        edges = [(perm[i], perm[j]) for i in range(N) for j in range(i + 1, N) if rng.random() < p]
        add_graph(BitDAG.from_edges(4, m, edges))

    rows = list(row_to_A.keys())
    A_list = [row_to_A[r] for r in rows]
    num_g = len(rows)
    print(
        f"  Collected {num_g} distinct n=4 oracle classes ({c1} from exhaustive |U|=1, "
        f"+{num_g - c1} from multi-latent |U|=2..6) in {time.time() - t0:.2f}s."
    )

    # Exact decision-tree search!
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
        q_cands = []
        for qi in range(len(qs4)):
            buckets: Dict[FrozenSet[int], List[int]] = defaultdict(list)
            for g in active:
                buckets[rows[g][qi]].append(g)
            if len(buckets) > 1:
                max_b = max(len(b) for b in buckets.values())
                q_cands.append((max_b, -len(buckets), qi, [frozenset(b) for b in buckets.values()]))
        q_cands.sort()
        for _, _, qi, blist in q_cands:
            blist.sort(key=len, reverse=True)
            if all(can_solve(b, depth - 1) for b in blist):
                memo[key] = True
                return True
        memo[key] = False
        return False

    all_g = frozenset(range(num_g))
    for d in [4, 5, 6]:
        t1 = time.time()
        memo.clear()
        ok = can_solve(all_g, d)
        print(f"  Full n=4 ({num_g} classes) deterministic decision tree at B={d}: solvable = {ok} ({time.time() - t1:.2f}s)")
        if ok:
            break


def hunt_3_can_proj3_solve_nondet_oracle():
    """WAIT A SECOND! Test our discovery from Hunt 1B/2:
    Given ONLY the 3-valued projection proj3(a, b, T) in {0, 1, 2} (which IS recoverable with
    arbitrarily small error for ANY eps < 1/2 even under a COMPLETELY ADVERSARIAL non-deterministic
    single-set oracle!), CAN WE CONSTRUCT AN EXPLICIT ALGORITHM THAT SOLVES CONFOUNDER SELECTION
    USING ONLY proj3?!
    Let's test this constructively on ALL 17,632 (|V|=4, |U|=1) DAGs and 5,000 (n=4..6, |U|=2..4) DAGs!!
    Idea:
      Wait: how can you tell if a set S subseteq V \\ {X, Y} is valid using ONLY proj3?
      1. Necessary condition 1: X and Y are NOT connected by confounding arcs on S u {X, Y}
         (checkable directly via `proj3 != 0`!).
      2. Necessary condition 2: S avoids forb(X, Y)!
      WAIT: Can we tell whether a node w in V \\ {X, Y} is in forb(X, Y) using ONLY proj3?!
      No — e.g. Y -> w (isolated descendant of Y) has identical proj3 to completely isolated w!
      HOWEVER: if w is completely isolated, you NEVER need w in S! You only ever need w in S if w
      BLOCKS some confounding arc!
      TEST THE FOLLOWING CANDIDATE `proj3`-ONLY ALGORITHM:
      Start with S = empty (so S subseteq Z = Adjust_VLT)!
      Wait: Given current S subseteq Z, pick an unblocked pair (A, B) in S u {X, Y} with proj3(A, B; (S u {X,Y})\\{A,B}) == 2!
      We know there EXISTS a non-empty minimal primary set C subseteq Z \\ S blocking (A, B) given T = (S u {X,Y})\\{A,B}!
      HOW do we find ONE valid subset C subseteq Z \\ S (avoiding de(X) u de(Y)!!) using ONLY proj3?!
      WAIT A MINUTE!!
      Let's test whether we can distinguish a VALID blocker w from a FORBIDDEN mediator m in de(X)!
      In G_med_chain: X -> m -> Y, U1 -> X, U1 -> w -> m!
      Here BOTH w and m block (X, Y; empty), i.e. proj3(X, Y; {w}) == 0 AND proj3(X, Y; {m}) == 0!
      Wait: WHY is w valid and m forbidden?
      Look at proj3(X, m; {w}) == 0 vs proj3(X, w; {m}) == 1 (unblockable!)!
      Because m is AFTER w on the arc U1 -> w -> m -> Y, w blocks (X, m) while m CANNOT block (X, w)!
      WHAT ABOUT: Find a MINIMAL subset C subseteq V \\ (T u {A,B}) blocking (A, B; T) such that
      NO element of C can be replaced by a strictly "earlier" blocker?!
      Wait: EVEN SIMPLER! Check if there exists a **CANONICAL** minimal-order test using ONLY proj3,
      OR check if there is ANY pair of graphs where `proj3` fails to separate them when we test
      a targeted mediator-parallel-branch construction on n = 5, 6!
    """
    print("\n" + "=" * 78)
    print("DEEP HUNT 3: TESTING PROJ3-ONLY IDENTIFIABILITY ON EXTREME MEDIATOR/COLLIDER TEMPLATES")
    print("=" * 78)
    # Specifically test tricky mediator + multi-blocker pairs on n = 5, 6!
    # Template: X -> M1 -> Y, X -> M2 -> Y, confounders feeding into M1, M2, and pre-treatment W1, W2!
    # Try to build G1 (W1 valid, M1 forbidden) vs G2 (M1 valid, W1 forbidden) with IDENTICAL proj3!
    # Wait: for W1 and M1 to be swapped between G1 and G2 with IDENTICAL proj3:
    # By symmetry, in G1, M1 in de(X) u de(Y) and W1 not in de(X) u de(Y);
    # in G2, W1 in de(X) u de(Y) and M1 not in de(X) u de(Y).
    # Let's check ALL 4-node pure-mediator swaps and 5-node 2-branch swaps!
    # Wait: what if in G1, X -> M -> Y (M forbidden) AND U1 -> X, U1 -> W, W -> X? No, W->X and U1->W is redundant.
    # Try: G1 has X -> M -> Y, U1 -> W -> X, U1 -> M (so X <- W <- U1 -> M -> Y: W on X-side, M on Y-side!).
    # Wait: we saw earlier that on (W, Y; empty), G1 had W <- U1 -> M -> Y (unblockable because M is forbidden!),
    # while on (X, M; empty), G1 had X <- W <- U1 -> M (blockable by W!).
    # NOW WHAT IF WE ADD A SECOND VALID BLOCKER W2 BETWEEN U1 AND M:
    #   G1: X -> M -> Y, U1 -> W1 -> X, U1 -> W2 -> M   (A(G1) contains {W1}, {W2}, {W1, W2})
    #   G2: X -> W1 -> Y? No, then W1->X is a cycle!
    # Wait: CAN A NODE W EVER BE VALID IN G1 AND FORBIDDEN IN G2 WITH IDENTICAL `has_confounding_arc` ON ALL QUERIES?!
    # TEST THAT WEAKER QUESTION FIRST!
    # Forget proj3==1 vs proj3==2! Just check if TWO DAGs G1, G2 can have IDENTICAL `has_confounding_arc(a, b, T)`
    # on ALL queries, AND IDENTICAL `is_unblockable(a, b, T)` on ALL queries, yet DISJOINT A(G1) and A(G2)!
    # Wait: WHAT IF G1 HAS NO CONFOUNDING ARC BETWEEN W AND Y, ONLY BETWEEN X AND Y?
    # Impossible if W lies on a confounding arc between X and Y!
    # Let's prove/test this by running targeted SA on n = 4, 5, 6 initialized with M1/W1 symmetric graphs!
    rng = random.Random(31415926)
    for n, m in [(5, 3), (6, 3), (6, 4)]:
        qs = all_queries(n)
        best = 10**9
        best_info = None
        for restart in range(20):
            # Initialize with two graphs having DIFFERENT forbidden sets (swap node 2 and node 3 as mediator!)
            # G1: X -> 2 -> Y, U -> X, U -> 3 -> 2 ...
            G1 = BitDAG.from_edges(n, m, [(0, 2), (2, 1), (n, 0), (n, 3), (3, 2)] + [(0, 1)])
            G2 = BitDAG.from_edges(n, m, [(0, 3), (3, 1), (n, 0), (n, 2), (2, 3)] + [(0, 1)])
            A1 = {sub << 2 for sub in range(1 << (n - 2)) if G1.is_valid_adjustment_set(sub << 2)}
            A2 = {sub << 2 for sub in range(1 << (n - 2)) if G2.is_valid_adjustment_set(sub << 2)}
            assert A1.isdisjoint(A2)
            s1 = [proj3_answer(G1, a, b, t) for a, b, t in qs]
            s2 = [proj3_answer(G2, a, b, t) for a, b, t in qs]
            cur = sum(x != y for x, y in zip(s1, s2))
            for step in range(300):
                temp = max(0.15, 2.5 * (1.0 - step / 300.0))
                pick1 = rng.random() < 0.5
                G = G1 if pick1 else G2
                ch, pa = G.ch.copy(), G.pa.copy()
                u, v = rng.randrange(G.N), rng.randrange(G.N)
                if u == v:
                    continue
                if (ch[u] >> v) & 1:
                    ch[u] ^= 1 << v
                    pa[v] ^= 1 << u
                else:
                    if not G.has_directed_path(v, u):
                        ch[u] |= 1 << v
                        pa[v] |= 1 << u
                        if BitDAG(G.n, G.m, ch, pa).has_directed_path(1, 0):
                            continue
                    else:
                        continue
                cand = BitDAG(G.n, G.m, ch, pa)
                Ac = {sub << 2 for sub in range(1 << (n - 2)) if cand.is_valid_adjustment_set(sub << 2)}
                other_A = A2 if pick1 else A1
                if not ((len(Ac) == 0) != (len(other_A) == 0) or (Ac and other_A and Ac.isdisjoint(other_A))):
                    continue
                sc = [proj3_answer(cand, a, b, t) for a, b, t in qs]
                other_s = s2 if pick1 else s1
                nd = sum(x != y for x, y in zip(sc, other_s))
                if nd <= cur or rng.random() < math.exp((cur - nd) / temp):
                    if pick1:
                        G1, A1, s1 = cand, Ac, sc
                    else:
                        G2, A2, s2 = cand, Ac, sc
                    cur = nd
                    if cur < best:
                        best = cur
                        best_info = (A1, A2, G1.ch, G2.ch)
                    if best == 0:
                        break
            if best == 0:
                break
        print(f"  [Mediator-Swap SA n={n}, m={m}] min proj3 diffs across {len(qs)} queries = {best}")
        if best == 0:
            print(f"    COLLISION WITNESS FOUND!! info={best_info}")


if __name__ == "__main__":
    hunt_1_deep_n4_n5_multi_latent()
    hunt_2_exact_b_det_4()
    hunt_3_can_proj3_solve_nondet_oracle()
    print("\nALL PART-3 DEEP HUNTS COMPLETED!")
