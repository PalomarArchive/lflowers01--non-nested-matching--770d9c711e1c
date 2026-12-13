#!/usr/bin/env python3
# Copyright 2026 Lucas Flowers.
#
# Licensed under the Apache License, Version 2.0 (the "License");
# you may not use this file except in compliance with the License.
# You may obtain a copy of the License at
#
#     https://www.apache.org/licenses/LICENSE-2.0
#
# Unless required by applicable law or agreed to in writing, software
# distributed under the License is distributed on an "AS IS" BASIS,
# WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
# See the License for the specific language governing permissions and
# limitations under the License.
"""Standalone pure-stdlib verifier for NonNestedMatching Ramsey theorems and companion remarks.

Independently recomputes and verifies from scratch (using only the Python 3 standard library
and verify/certificates.json):
1. Definitional isomorphism across Challenge.IsNonNestedMatching, sorted-endpoint strict
   monotonicity, 1221-pattern avoidance, and FIFO 1-queue sweep across 85,153 4-way predicate
   comparisons over four enumerated input passes (with overlaps between passes): exhaustive
   over all 2^(m^2) subsets of Fin m x Fin m for m = 0..4 (66,067), exhaustive over all
   2^C(m, 2) upper-triangular subsets for m = 0..5 (1,100), all size-<=3 subsets of
   Fin 5 x Fin 5 (2,626), and all 15 * 2^10 single-bad-pair augmentations on m = 5 (15,360).
2. General Cockayne-Lorimer lower-bound witnesses c(i, j) = decide(k - 1 <= i) for all
   1 <= k <= n <= 7 and 0 <= m < 2*n + k - 1.
3. Seven JSON decision-tree certificates in verify/certificates.json (modelling leaf/path
   soundness with additional topological-index and non-redundant-branch checks beyond Lean's
   inductive CertTree): the five trees exported in NonNestedMatching/CertData.lean for (5, 2),
   (8, 3), (11, 4) Variant C, and (14, 5) (same-colour and opposite-colour), plus two
   JSON-only trees for (2, 1) [1 leaf] and (11, 4) Variant B [64 leaves], alongside boundary
   safe-3 / safe-4 forcing checks.
4. Exhaustive 2^10 = 1,024 K_4 boundary verification for R*(4, n) = 2n + 3 (n >= 5), both
   (a) a 9-rule <= 1-hole prefix grouping covering all 2^21 = 2,097,152 K_7 colourings
   (31 * 2^16 non-all-false base-5 assignments + 65,536 all-false extensions) and (b) direct
   replay of Table 2's 5-cross-edge 9-branch decision tree from NonNestedMatching/OffDiagonal.lean
   across all 2^15 = 32,768 residual K_7 colourings, plus arithmetic transition checks for
   1 <= k <= 5 and {0, 1}-peeling R_nn(n) <= 4n - 6 (n >= 5).
5. Polarized colouring G_polar(n) (polarColoring n on 3n - 1): avoidance of monochromatic
   K_{2n-1} and spanning K_{n-1, 2n}, safe-edge confinement to A^2 union C^2, and
   2*(a + b) <= |S| for |S| <= n - 2 (n = 3..6), plus Remark 5.4 companion checks: endpoint
   degrees (n = 3..7), exact least subset-size thresholds on G_polar(n) for n = 3, 4, 5
   (extended to n = 6, 7 with --polar-n67), and
   exhaustive verification across all 1,969 subsets S of K_11 with 3 <= |S| <= 9 on the
   8-blue-edge colouring (0 qualifying reductions with 1 <= a, b <= 3 and
   |S| <= min(2a + b, a + 2b)).
6. Mandatory failing negative controls (--selfcheck): leaf-edge corruptions in (11, 4) and
   (14, 5), sub-threshold m = 3n - 2, and horizon breaches |S| = n and |S| = n + 1 on G_polar(3).
"""
from __future__ import annotations

import argparse
from collections import deque
import copy
import itertools
import json
from pathlib import Path
import sys
import time

Edge = tuple[int, int]


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AssertionError(f"Verification failed: {message}")


# ---------------------------------------------------------------------------
# 1. Four independent characterizations of non-nested matchings
# ---------------------------------------------------------------------------


def nested(e: Edge, f: Edge) -> bool:
    return (e[0] < f[0] and f[1] < e[1]) or (f[0] < e[0] and e[1] < f[1])


def is_matching_challenge(edges: tuple[Edge, ...] | list[Edge] | set[Edge]) -> bool:
    mlist = list(edges)
    if len(mlist) != len(set(mlist)):
        return False
    for e in mlist:
        if not (e[0] < e[1]):
            return False
    for i, e in enumerate(mlist):
        for j, f in enumerate(mlist):
            if i != j:
                if not (e[0] != f[0] and e[0] != f[1] and e[1] != f[0] and e[1] != f[1]):
                    return False
    return True


def is_nn_challenge(edges: tuple[Edge, ...] | list[Edge] | set[Edge]) -> bool:
    mlist = list(edges)
    return is_matching_challenge(mlist) and all(
        not nested(e, f) for e in mlist for f in mlist
    )


def is_nn_sorted_mono(edges: tuple[Edge, ...] | list[Edge]) -> bool:
    mlist = list(edges)
    if len(mlist) != len(set(mlist)) or any(u >= v for u, v in mlist):
        return False
    pts = [x for e in mlist for x in e]
    if len(set(pts)) != 2 * len(mlist):
        return False
    ordered = sorted(mlist, key=lambda e: e[0])
    return all(
        ordered[i][0] < ordered[i + 1][0] and ordered[i][1] < ordered[i + 1][1]
        for i in range(len(ordered) - 1)
    )


def is_nn_1221_avoiding(edges: tuple[Edge, ...] | list[Edge]) -> bool:
    mlist = list(edges)
    if len(mlist) != len(set(mlist)) or any(u >= v for u, v in mlist):
        return False
    pts = [x for e in mlist for x in e]
    if len(set(pts)) != 2 * len(mlist):
        return False
    label: dict[int, int] = {}
    for idx, (u, v) in enumerate(sorted(mlist)):
        label[u] = idx
        label[v] = idx
    word = [label[x] for x in sorted(pts)]
    wlen = len(word)
    for a in range(wlen):
        for b in range(a + 1, wlen):
            for c in range(b + 1, wlen):
                if word[b] == word[c]:
                    for d in range(c + 1, wlen):
                        if word[a] == word[d]:
                            return False
    return True


def is_nn_fifo_queue(edges: tuple[Edge, ...] | list[Edge]) -> bool:
    mlist = list(edges)
    if len(mlist) != len(set(mlist)) or any(u >= v for u, v in mlist):
        return False
    deg: dict[int, int] = {}
    for u, v in mlist:
        deg[u] = deg.get(u, 0) + 1
        deg[v] = deg.get(v, 0) + 1
    if any(d != 1 for d in deg.values()):
        return False
    left_to_right = {u: v for u, v in mlist}
    right_set = {v for _, v in mlist}
    q: deque[int] = deque()
    for x in sorted(deg):
        if x in right_set:
            if not q or q[0] != x:
                return False
            q.popleft()
        if x in left_to_right:
            q.append(left_to_right[x])
    return len(q) == 0


def check_definitional_isomorphism() -> dict:
    total_subsets = 0
    mismatches = 0
    motzkin_ut_counts: dict[str, int] = {}
    full_pair_counts_0_to_4: dict[str, int] = {}

    # Exhaustive over ALL subsets of Fin m x Fin m (including i >= j) for m = 0..4
    for m in range(5):
        all_pairs = [(i, j) for i in range(m) for j in range(m)]
        pos = 0
        for r in range(len(all_pairs) + 1):
            for sub in itertools.combinations(all_pairs, r):
                vals = (
                    is_nn_challenge(sub),
                    is_nn_sorted_mono(sub),
                    is_nn_1221_avoiding(sub),
                    is_nn_fifo_queue(sub),
                )
                total_subsets += 1
                if vals[0]:
                    pos += 1
                if len(set(vals)) != 1:
                    mismatches += 1
        full_pair_counts_0_to_4[str(m)] = pos

    # Exhaustive over all upper-triangular subsets for m = 0..5, plus m = 5 non-UT subsets
    for m in range(6):
        ut_pairs = [(i, j) for i in range(m) for j in range(i + 1, m)]
        pos_ut = 0
        for r in range(len(ut_pairs) + 1):
            for sub in itertools.combinations(ut_pairs, r):
                vals = (
                    is_nn_challenge(sub),
                    is_nn_sorted_mono(sub),
                    is_nn_1221_avoiding(sub),
                    is_nn_fifo_queue(sub),
                )
                total_subsets += 1
                if vals[0]:
                    pos_ut += 1
                if len(set(vals)) != 1:
                    mismatches += 1
        motzkin_ut_counts[str(m)] = pos_ut

    # On m = 5: all subsets of Fin 5 x Fin 5 of size <= 3 (covers all possible matchings
    # since max matching size on 5 vertices is 2, plus 1-edge violations) and all 15*1024
    # upper-triangular subsets augmented with a non-upper-triangular pair (i >= j).
    all5 = [(i, j) for i in range(5) for j in range(5)]
    for r in range(4):
        for sub in itertools.combinations(all5, r):
            vals = (
                is_nn_challenge(sub),
                is_nn_sorted_mono(sub),
                is_nn_1221_avoiding(sub),
                is_nn_fifo_queue(sub),
            )
            total_subsets += 1
            if len(set(vals)) != 1:
                mismatches += 1

    ut5 = [(i, j) for i in range(5) for j in range(i + 1, 5)]
    non_ut5 = [(i, j) for i in range(5) for j in range(5) if i >= j]
    for bad_pair in non_ut5:
        for r in range(len(ut5) + 1):
            for sub in itertools.combinations(ut5, r):
                aug = sub + (bad_pair,)
                vals = (
                    is_nn_challenge(aug),
                    is_nn_sorted_mono(aug),
                    is_nn_1221_avoiding(aug),
                    is_nn_fifo_queue(aug),
                )
                total_subsets += 1
                if any(vals) or len(set(vals)) != 1:
                    mismatches += 1

    require(mismatches == 0, f"definitional isomorphism mismatches: {mismatches}")
    require(
        [motzkin_ut_counts[str(m)] for m in range(6)] == [1, 1, 2, 4, 9, 21],
        f"unexpected Motzkin counts: {motzkin_ut_counts}",
    )
    require(
        [full_pair_counts_0_to_4[str(m)] for m in range(5)] == [1, 1, 2, 4, 9],
        f"unexpected full-pair counts: {full_pair_counts_0_to_4}",
    )
    return {
        "pass": True,
        "subsets_checked": total_subsets,
        "mismatches": mismatches,
        "motzkin_counts_m_0_to_5": motzkin_ut_counts,
        "full_fin_m_sq_exhausted_up_to": 4,
        "m5_non_upper_tri_augmented_checked": len(non_ut5) * (1 << len(ut5)),
    }


# ---------------------------------------------------------------------------
# Exact non-nested matching finder & safe-edge helpers
# ---------------------------------------------------------------------------


def find_nn_matching_adj(adj_out: list[int], m: int, r: int) -> list[Edge] | None:
    """Exact non-nested r-matching solver via suffix 2D-chain DP + endpoint-disjoint DFS."""
    if r == 0:
        return []
    if 2 * r > m:
        return None
    cap_b = [[0] * (r + 1) for _ in range(m + 1)]
    best = [-1] * (r + 1)
    best[0] = m
    cap_b[m] = list(best)
    active_mask = 0
    for a in range(m - 1, -1, -1):
        row = adj_out[a]
        if row:
            active_mask |= (1 << a) | row
            for rem in range(r, 0, -1):
                lim = best[rem - 1]
                if lim > a + 1:
                    cand = row & ((1 << lim) - 1)
                    if cand:
                        hb = cand.bit_length() - 1
                        if hb > best[rem]:
                            best[rem] = hb
        cap_b[a] = list(best)
    if best[r] < 1 or active_mask.bit_count() < 2 * r:
        return None
    out: list[Edge] = [(0, 0)] * r

    def dfs(t: int, min_a: int, min_b: int, used: int) -> bool:
        if t == r:
            return True
        rem = r - t
        if cap_b[min_a][rem] < min_b:
            return False
        avail = active_mask & ~used & ~((1 << min_a) - 1)
        if avail.bit_count() < 2 * rem:
            return False
        a_bits = avail
        while a_bits:
            lsb_a = a_bits & -a_bits
            a = lsb_a.bit_length() - 1
            a_bits ^= lsb_a
            if a > m - 2 * rem or cap_b[a][rem] < min_b:
                break
            lim_next = cap_b[a + 1][rem - 1]
            lo_b = a + 1 if a + 1 > min_b else min_b
            if lim_next <= lo_b:
                continue
            cand_b = adj_out[a] & ~used & ~((1 << lo_b) - 1) & ((1 << lim_next) - 1)
            while cand_b:
                lsb_b = cand_b & -cand_b
                b = lsb_b.bit_length() - 1
                cand_b ^= lsb_b
                out[t] = (a, b)
                if dfs(t + 1, a + 1, b + 1, used | lsb_a | lsb_b):
                    return True
        return False

    if dfs(0, 0, 1, 0):
        res = list(out)
        require(len(res) == r and is_nn_challenge(res), "internal matcher soundness failure")
        return res
    return None


def max_nn_matching(edges: list[Edge], m: int, cap: int | None = None) -> tuple[int, list[Edge]]:
    lim = (m // 2) if cap is None else min(cap, m // 2)
    adj = [0] * m
    for u, v in edges:
        if 0 <= u < v < m:
            adj[u] |= 1 << v
    for r in range(lim, 0, -1):
        mt = find_nn_matching_adj(adj, m, r)
        if mt is not None:
            return r, mt
    return 0, []


def safe_edges_exact(m: int, S: tuple[int, ...] | list[int]) -> list[Edge]:
    """Exact mirror of NonNestedMatching.Lifting.IsSafeEdge on Fin m."""
    s_sorted = sorted(set(S))
    s_set = set(s_sorted)
    rem = [x for x in range(m) if x not in s_set]
    rem_edges = [(rem[i], rem[j]) for i in range(len(rem)) for j in range(i + 1, len(rem))]
    cand_edges = [
        (s_sorted[i], s_sorted[j])
        for i in range(len(s_sorted))
        for j in range(i + 1, len(s_sorted))
    ]
    return [e for e in cand_edges if not any(nested(e, f) for f in rem_edges)]


# ---------------------------------------------------------------------------
# 2. General Cockayne-Lorimer lower-bound witnesses
# ---------------------------------------------------------------------------


def check_cockayne_lorimer_single(m: int, k: int, n: int) -> tuple[bool, dict]:
    """Evaluate c(i, j) = decide(k - 1 <= i) on Fin m against HasNonNestedRamsey m k n."""
    false_edges: list[Edge] = []
    true_edges: list[Edge] = []
    for i in range(m):
        for j in range(i + 1, m):
            if k - 1 <= i:
                true_edges.append((i, j))
            else:
                false_edges.append((i, j))
    max_f, mf = max_nn_matching(false_edges, m, k)
    max_t, mt = max_nn_matching(true_edges, m, n)
    avoids = (max_f < k) and (max_t < n)
    return avoids, {
        "m": m,
        "k": k,
        "n": n,
        "max_false_nn": max_f,
        "max_true_nn": max_t,
        "sample_false": mf,
        "sample_true": mt,
    }


def check_cockayne_lorimer_lower_bounds() -> dict:
    triples_checked = 0
    diag_triples_checked = 0
    for k in range(1, 8):
        for n in range(k, 8):
            threshold = 2 * n + k - 1
            for m in range(0, threshold):
                avoids, info = check_cockayne_lorimer_single(m, k, n)
                require(avoids, f"Cockayne-Lorimer witness failed to avoid ({k}, {n}) at m={m}: {info}")
                triples_checked += 1
                if k == n:
                    diag_triples_checked += 1
    return {
        "pass": True,
        "k_n_range": "1 <= k <= n <= 7",
        "triples_verified": triples_checked,
        "diagonal_triples_verified": diag_triples_checked,
    }


# ---------------------------------------------------------------------------
# 3. Pure-matching decision-tree certificates
# ---------------------------------------------------------------------------


def verify_cert_tree_spec(spec: dict) -> tuple[bool, str, dict]:
    """Standalone leaf/path soundness checker for JSON tree encodings (adds topological-index
    and non-redundant-branch checks beyond Lean's inductive CertTree verifier)."""
    m = spec["m"]
    k_false = spec["k_false"]
    n_true = spec["n_true"]
    init_f = {(int(u), int(v)) for u, v in spec["fixed_false"]}
    init_t = {(int(u), int(v)) for u, v in spec["fixed_true"]}
    nodes = spec["nodes"]
    root = spec["root"]

    if not init_f.isdisjoint(init_t):
        return False, "disjoint_init_failed", {}
    for u, v in init_f | init_t:
        if not (0 <= u < v < m):
            return False, "init_edge_bounds_failed", {}
    if not (0 <= root < len(nodes)):
        return False, "invalid_root_index", {}

    leaf_paths = 0
    max_depth = 0
    visited_nodes: set[int] = set()

    def walk(nid: int, fixed_f: frozenset[Edge], fixed_t: frozenset[Edge], depth: int) -> tuple[bool, str]:
        nonlocal leaf_paths, max_depth
        if not (0 <= nid < len(nodes)):
            return False, "node_index_out_of_range"
        visited_nodes.add(nid)
        nd = nodes[nid]
        kind = nd[0]
        if kind == 0:
            _, col, raw_edges = nd
            if not isinstance(col, bool):
                return False, "leaf_color_not_bool"
            es = [(int(e[0]), int(e[1])) for e in raw_edges]
            target_sz = n_true if col else k_false
            if len(es) != target_sz:
                return False, "leaf_wrong_cardinality"
            if not is_nn_challenge(es) or not is_nn_sorted_mono(es):
                return False, "leaf_not_nonnested_matching"
            pool = fixed_t if col else fixed_f
            if not all(e in pool for e in es):
                return False, "leaf_edge_not_fixed"
            leaf_paths += 1
            if depth > max_depth:
                max_depth = depth
            return True, "ok"
        if kind == 1:
            _, u, v, on_f, on_t = nd
            e = (int(u), int(v))
            if not (0 <= e[0] < e[1] < m):
                return False, "branch_edge_not_upper_tri"
            if not (on_f < nid and on_t < nid):
                return False, "branch_not_topological"
            if e in fixed_f or e in fixed_t:
                return False, "branch_queries_already_fixed_edge"
            ok_f, reason_f = walk(on_f, fixed_f | {e}, fixed_t, depth + 1)
            if not ok_f:
                return False, reason_f
            ok_t, reason_t = walk(on_t, fixed_f, fixed_t | {e}, depth + 1)
            if not ok_t:
                return False, reason_t
            return True, "ok"
        return False, "unknown_node_kind"

    ok, reason = walk(root, frozenset(init_f), frozenset(init_t), 0)
    stats = {
        "m": m,
        "k_false": k_false,
        "n_true": n_true,
        "fixed_false_count": len(init_f),
        "fixed_true_count": len(init_t),
        "leaf_paths": leaf_paths,
        "reachable_nodes": len(visited_nodes),
        "max_depth": max_depth,
    }
    return ok, reason, stats


def check_all_safe3_and_safe4_forcings() -> dict:
    """Verify all safe-subset pre-forcing lemmas used before the decision trees."""
    # Safe-3 subsets on m >= 5: {0,1,2}, {0,1,3}, {m-3,m-2,m-1}, {m-4,m-2,m-1}
    for m in (8, 11, 14):
        for S in ((0, 1, 2), (0, 1, 3), (m - 3, m - 2, m - 1), (m - 4, m - 2, m - 1)):
            se = safe_edges_exact(m, S)
            require(len(se) == 3, f"safe-3 subset {S} on Fin {m} does not have all 3 edges safe")

    # Safe-4 subsets {0,1,2,3} and {m-4,m-3,m-2,m-1} on m = 11, 14 have all 6 edges safe
    for m in (11, 14):
        for S in ((0, 1, 2, 3), (m - 4, m - 3, m - 2, m - 1)):
            se = safe_edges_exact(m, S)
            require(len(se) == 6, f"safe-4 subset {S} on Fin {m} does not have all 6 edges safe")

    # Same-color residual matchings:
    require(is_nn_challenge([(0, 2), (1, 3), (6, 7)]), "m=8 same-color residual M_3 invalid")
    require(is_nn_challenge([(0, 2), (1, 3), (7, 9), (8, 10)]), "m=11 same-color residual M_4 invalid")

    # m = 14 same-color middle K_6 forcing: for every 4 <= u < v <= 9 (15 edges),
    # {(0,2), (1,3), (u,v), (10,12), (11,13)} is a valid non-nested 5-matching
    mid_edges = [(u, v) for u in range(4, 10) for v in range(u + 1, 10)]
    require(len(mid_edges) == 15, "expected 15 middle edges in {4..9}")
    for u, v in mid_edges:
        m5 = [(0, 2), (1, 3), (u, v), (10, 12), (11, 13)]
        require(is_nn_challenge(m5), f"m=14 middle unit matching invalid for {(u, v)}")

    return {
        "safe3_verified_m": [8, 11, 14],
        "safe4_verified_m": [11, 14],
        "m8_same_color_residual": [[0, 2], [1, 3], [6, 7]],
        "m11_same_color_residual": [[0, 2], [1, 3], [7, 9], [8, 10]],
        "m14_same_color_middle_unit_leaves": len(mid_edges),
    }


def check_decision_tree_certificates(certs: dict) -> dict:
    trees = certs["trees"]
    expected_leaves = {
        "m2_n1_wlog_01_false": 1,
        "m5_n2_wlog_02_false": 5,
        "m8_n3_opp_10_forced": 8,
        "m11_n4_opp_variant_C_10_forced": 67,
        "m11_n4_opp_variant_B_12_forced": 64,
        "m14_n5_same_27_forced": 35,
        "m14_n5_opp_12_forced": 630,
    }
    verified_trees: dict[str, dict] = {}
    for name, exp_leaves in expected_leaves.items():
        require(name in trees, f"missing certificate tree: {name}")
        ok, reason, stats = verify_cert_tree_spec(trees[name])
        require(ok, f"certificate {name} failed verification: {reason}")
        require(
            stats["leaf_paths"] == exp_leaves,
            f"certificate {name} leaf count {stats['leaf_paths']} != {exp_leaves}",
        )
        verified_trees[name] = stats

    # Also exhaustively cross-check HasMonoNonNestedMatching (2, 1) and (5, 2) over all colorings
    for m, n in ((2, 1), (5, 2)):
        edges = [(i, j) for i in range(m) for j in range(i + 1, m)]
        nn_ms = [sub for sub in itertools.combinations(edges, n) if is_nn_challenge(sub)]
        for mask in range(1 << len(edges)):
            ok_m = any(
                len({(mask >> edges.index(e)) & 1 for e in sub}) == 1 for sub in nn_ms
            )
            require(ok_m, f"exhaustive coloring check failed at ({m}, {n}), mask={mask}")

    forcing_summary = check_all_safe3_and_safe4_forcings()
    return {
        "pass": True,
        "trees": verified_trees,
        "pre_forcing_reductions": forcing_summary,
        "exhaustive_full_coloring_crosschecks": ["(2, 1): 2/2", "(5, 2): 1024/1024"],
    }


# ---------------------------------------------------------------------------
# 4. K_4 (2^10) and K_7 (2^21, 9-rule <= 1-hole) prefix certs + transitions
# ---------------------------------------------------------------------------

K7_NINE_RULES: list[tuple[tuple[int, ...], int, int, str]] = [
    ((0, 1), 0, 1, "contigPrefix(s=2)"),
    ((0, 1, 2), 1, 1, "contigPrefix(s=3)"),
    ((0, 1, 3), 1, 1, "singleHolePrefix(s=3,p=2)"),
    ((0, 1, 2, 3), 2, 1, "contigPrefix(s=4)"),
    ((0, 1, 2, 4), 2, 1, "singleHolePrefix(s=4,p=3)"),
    ((0, 1, 2, 4, 5), 1, 2, "singleHolePrefix(s=5,p=3)"),
    ((0, 1, 2, 3, 4, 5), 2, 2, "contigPrefix(s=6)"),
    ((0, 1, 2, 3, 5, 6), 2, 2, "singleHolePrefix(s=6,p=4)"),
    ((0, 1, 2, 3, 4, 6), 2, 2, "singleHolePrefix(s=6,p=5)"),
]


def is_le_one_hole_prefix(S: tuple[int, ...]) -> bool:
    if not S:
        return True
    s_max = S[-1]
    missing = [x for x in range(s_max + 1) if x not in set(S)]
    if len(missing) == 0:
        return S == tuple(range(len(S)))
    if len(missing) == 1:
        p = missing[0]
        return 1 <= p <= s_max and S == tuple(x for x in range(s_max + 1) if x != p)
    return False


def check_transition_rule(k: int, n: int, sz: int, a: int, b: int) -> tuple[bool, dict]:
    m = 2 * n + k - 1
    kp = k - a
    np_ = n - b
    rem_m = m - sz
    req_m = 2 * max(kp, np_) + min(kp, np_) - 1
    nat_ok = (0 <= a <= k) and (0 <= b <= n) and (sz <= m)
    order_ok = 1 <= kp <= np_
    count_ok = rem_m >= req_m
    progress_ok = (kp + np_) < (k + n)
    valid = nat_ok and order_ok and count_ok and progress_ok
    return valid, {
        "k": k,
        "n": n,
        "m": m,
        "S_size": sz,
        "a": a,
        "b": b,
        "target": [kp, np_],
        "rem_m": rem_m,
        "req_m": req_m,
        "valid": valid,
    }


def check_prefix_certificates_and_transitions() -> dict:
    # 4A. Exhaustive 2^10 = 1,024 K_4 boundary verification for R*(4, n) = 2n + 3 (n >= 5)
    k4_boundary_results: dict[str, dict] = {}
    for m in (8, 13):
        rel10 = [
            (0, 1), (0, 2), (1, 2), (0, 3), (1, 3),
            (m - 2, m - 1), (m - 3, m - 1), (m - 3, m - 2), (m - 4, m - 1), (m - 4, m - 2),
        ]
        s3_sets = [(0, 1, 2), (0, 1, 3), (m - 3, m - 2, m - 1), (m - 4, m - 2, m - 1)]
        for S in [(0, 1), (m - 2, m - 1)] + s3_sets:
            se = safe_edges_exact(m, S)
            require(len(se) == len(S) * (len(S) - 1) // 2, f"unsafe edge in {S} at m={m}")
        counts = {"safe2_true_end": 0, "safe3_bichrom": 0, "false_4matching": 0, "unhandled": 0}
        for mask10 in range(1 << 10):
            col = {rel10[i]: bool((mask10 >> i) & 1) for i in range(10)}
            if col[(0, 1)] or col[(m - 2, m - 1)]:
                counts["safe2_true_end"] += 1
                continue
            if any(
                {col[(S[0], S[1])], col[(S[0], S[2])], col[(S[1], S[2])]} == {False, True}
                for S in s3_sets
            ):
                counts["safe3_bichrom"] += 1
                continue
            m4 = [(0, 2), (1, 3), (m - 4, m - 2), (m - 3, m - 1)]
            if all(not col[e] for e in m4) and is_nn_challenge(m4):
                counts["false_4matching"] += 1
            else:
                counts["unhandled"] += 1
        require(
            counts == {"safe2_true_end": 768, "safe3_bichrom": 255, "false_4matching": 1, "unhandled": 0},
            f"K_4 2^10 boundary check failed at m={m}: {counts}",
        )
        k4_boundary_results[f"m={m}"] = counts

    # Single K_4 {0..3} 2^6 = 64 prefix check
    edges4 = [(i, j) for i in range(4) for j in range(i + 1, 4)]
    k4_prefix_unhandled = 0
    for mask6 in range(1 << 6):
        col4 = {edges4[i]: bool((mask6 >> i) & 1) for i in range(6)}
        if col4[(0, 1)] or ({col4[(0, 1)], col4[(0, 2)], col4[(1, 2)]} == {False, True}) or (
            {col4[(0, 1)], col4[(0, 3)], col4[(1, 3)]} == {False, True}
        ):
            continue
        if not (not col4[(0, 2)] and not col4[(1, 3)] and is_nn_challenge([(0, 2), (1, 3)])):
            k4_prefix_unhandled += 1
    require(k4_prefix_unhandled == 0, "K_4 2^6 prefix check failed")

    # 4B. Exhaustive 2^21 verification of 9-rule <= 1-hole prefix certificate on K_7
    safe_k7: dict[tuple[int, ...], list[Edge]] = {}
    for S, a, b, _kind in K7_NINE_RULES:
        require(is_le_one_hole_prefix(S), f"rule subset {S} is not a <= 1-hole prefix")
        require(b >= 1 and a + 2 * b >= len(S) and b - a <= 1, f"invalid (a, b) on {S}: {(a, b)}")
        se8 = safe_edges_exact(8, S)
        for m_test in (11, 14, 16, 20):
            require(safe_edges_exact(m_test, S) == se8, f"safe edges not m-invariant for {S}")
            rev_S = tuple(sorted(m_test - 1 - x for x in S))
            se_right = safe_edges_exact(m_test, rev_S)
            mapped = sorted((m_test - 1 - v, m_test - 1 - u) for u, v in se8)
            require(se_right == mapped, f"right mirror safe-edge mismatch for {S} at m={m_test}")
        safe_k7[S] = se8

    base5 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3)]
    complement_base5_covered = 0
    for mask5 in range(1, 1 << 5):
        col5 = {base5[i]: bool((mask5 >> i) & 1) for i in range(5)}
        hit = False
        for S, a, b, _ in K7_NINE_RULES[:3]:
            se = safe_k7[S]
            af, _ = max_nn_matching([e for e in se if not col5[e]], 7, a)
            bt, _ = max_nn_matching([e for e in se if col5[e]], 7, b)
            if af >= a and bt >= b:
                hit = True
                break
        require(hit, f"non-all-false base5 mask {mask5} not covered by rules 1..3")
        complement_base5_covered += 1
    require(complement_base5_covered == 31, "expected 31 non-all-false base5 configurations")

    edges7 = [(i, j) for i in range(7) for j in range(i + 1, 7)]
    free16 = [e for e in edges7 if e not in set(base5)]
    require(len(free16) == 16, "expected 16 free edges in K_7 outside base5")

    false_m3_cases = 0
    rule_hits = {f"{list(S)}:(a={a},b={b})": 0 for S, a, b, _ in K7_NINE_RULES}
    uncovered_forced = 0
    for mask16 in range(1 << 16):
        col7 = {e: False for e in base5}
        for idx, e in enumerate(free16):
            col7[e] = bool((mask16 >> idx) & 1)
        f_edges = [e for e in edges7 if not col7[e]]
        f3, _ = max_nn_matching(f_edges, 7, 3)
        if f3 >= 3:
            false_m3_cases += 1
            continue
        covered = False
        for S, a, b, _ in K7_NINE_RULES[3:]:
            se = safe_k7[S]
            bt, _ = max_nn_matching([e for e in se if col7[e]], 7, b)
            if bt < b:
                continue
            af, _ = max_nn_matching([e for e in se if not col7[e]], 7, a)
            if af >= a:
                rule_hits[f"{list(S)}:(a={a},b={b})"] += 1
                covered = True
                break
        if not covered:
            uncovered_forced += 1

    require(uncovered_forced == 0, f"uncovered K_7 colorings: {uncovered_forced}")
    require(false_m3_cases + sum(rule_hits.values()) == (1 << 16), "K_7 2^16 partition mismatch")
    total_2pow21_covered = complement_base5_covered * (1 << 16) + (1 << 16)
    require(total_2pow21_covered == (1 << 21), "K_7 2^21 total mismatch")

    # Verify disjointness of left K_7 M_3 and right K_4 {(m-4,m-2),(m-3,m-1)} for m >= 11 (n >= 6 -> m >= 16)
    for m_sep in (11, 16):
        for m3_left in [((0, 1), (2, 3), (4, 6)), ((0, 3), (1, 5), (2, 6))]:
            comb = list(m3_left) + [(m_sep - 4, m_sep - 2), (m_sep - 3, m_sep - 1)]
            require(is_nn_challenge(comb), f"K_7 + right K_4 separation failed at m={m_sep}")

    # 4B2. Direct replay of Table 2's 5-cross-edge 9-branch tree (NonNestedMatching/OffDiagonal.lean)
    # across all 2^15 = 32,768 residual colourings of K_7 given all-false K_4 = {0,1,2,3} and
    # right-end false 2-matching M_R^suf = {(12,14),(13,15)} on Fin 16.
    k4_edges = {(i, j) for i in range(4) for j in range(i + 1, 4)}
    rem15 = [e for e in edges7 if e not in k4_edges]
    require(len(rem15) == 15, "expected 15 residual K_7 edges outside K_4")
    m_suf = [(12, 14), (13, 15)]
    s_05 = set(safe_edges_exact(16, (0, 1, 2, 3, 4, 5)))
    s_h5 = set(safe_edges_exact(16, (0, 1, 2, 3, 4, 6)))
    s_h4 = set(safe_edges_exact(16, (0, 1, 2, 3, 5, 6)))
    tab2_counts = [0] * 9
    for mask15 in range(1 << 15):
        c7 = {e: False for e in k4_edges}
        for idx, e in enumerate(rem15):
            c7[e] = bool((mask15 >> idx) & 1)
        if c7[(2, 4)]:
            if c7[(3, 6)]:
                b_idx, kind, data = 0, "safe", (s_h5, [(0, 2), (1, 3)], [(2, 4), (3, 6)])
            elif not c7[(2, 5)]:
                b_idx, kind, data = 1, "m5", [(0, 1), (2, 5), (3, 6)] + m_suf
            elif not c7[(1, 4)]:
                b_idx, kind, data = 2, "m5", [(0, 2), (1, 4), (3, 6)] + m_suf
            else:
                b_idx, kind, data = 3, "safe", (s_05, [(0, 2), (1, 3)], [(1, 4), (2, 5)])
        else:
            if not c7[(3, 5)]:
                b_idx, kind, data = 4, "m5", [(0, 1), (2, 4), (3, 5)] + m_suf
            elif not c7[(3, 6)]:
                b_idx, kind, data = 5, "m5", [(0, 1), (2, 4), (3, 6)] + m_suf
            elif c7[(2, 5)]:
                b_idx, kind, data = 6, "safe", (s_h4, [(0, 2), (1, 3)], [(2, 5), (3, 6)])
            elif c7[(1, 4)]:
                b_idx, kind, data = 7, "safe", (s_05, [(0, 2), (1, 3)], [(1, 4), (3, 5)])
            else:
                b_idx, kind, data = 8, "m5", [(0, 3), (1, 4), (2, 5)] + m_suf
        tab2_counts[b_idx] += 1
        if kind == "m5":
            m5_edges: list[Edge] = data  # type: ignore[assignment]
            require(
                is_nn_challenge(m5_edges) and all(not c7[e] for e in m5_edges[:3]),
                f"Table 2 branch {b_idx + 1} invalid red M_5",
            )
        else:
            se_set, mr, mb = data  # type: ignore[misc]
            require(
                is_nn_challenge(mr) and is_nn_challenge(mb)
                and all(e in se_set and not c7[e] for e in mr)
                and all(e in se_set and c7[e] for e in mb),
                f"Table 2 branch {b_idx + 1} invalid safe (2,2)-reduction",
            )
    require(
        tab2_counts == [8192, 4096, 2048, 2048, 8192, 4096, 2048, 1024, 1024],
        f"Table 2 branch counts mismatch: {tab2_counts}",
    )

    # 4C. Unified boundary step checks for k = 1, 2, 3 and arithmetic transitions for k = 1..5
    # k = 1 (n >= 2, m = 2n >= 4): {0, 1} safe-2 peel (0, 1) if c(0,1)=True else False M_1={(0,1)}
    for n in range(2, 40):
        ok, _ = check_transition_rule(1, n, 2, 0, 1)
        require(ok, f"k=1 transition failed at n={n}")
    # k = 2 (n >= 3, m = 2n + 1 >= 7): {(0,1), (m-2,m-1)} either True peel (2,0,1) or separated False M_2
    for mask2 in range(4):
        c01, c_end = bool(mask2 & 1), bool((mask2 >> 1) & 1)
        if not (c01 or c_end):
            require(is_nn_challenge([(0, 1), (7 - 2, 7 - 1)]), "k=2 separated False M_2 invalid")
    for n in range(3, 40):
        ok, _ = check_transition_rule(2, n, 2, 0, 1)
        require(ok, f"k=2 transition failed at n={n}")
    # k = 3 (n >= 4, m = 2n + 2 >= 10): left K_4 {0..3} + right {m-2,m-1} (6 relevant edges -> 2^6 = 64)
    rel_k3 = [(0, 1), (0, 2), (1, 2), (0, 3), (1, 3), (8, 9)]
    for mask_k3 in range(1 << 6):
        ck3 = {rel_k3[i]: bool((mask_k3 >> i) & 1) for i in range(6)}
        if ck3[(0, 1)] or ck3[(8, 9)]:
            continue
        if {ck3[(0, 1)], ck3[(0, 2)], ck3[(1, 2)]} == {False, True}:
            continue
        if {ck3[(0, 1)], ck3[(0, 3)], ck3[(1, 3)]} == {False, True}:
            continue
        require(
            not ck3[(0, 2)] and not ck3[(1, 3)] and not ck3[(8, 9)]
            and is_nn_challenge([(0, 2), (1, 3), (8, 9)]),
            "k=3 step failed",
        )
    for n in range(4, 40):
        for sz, a, b in ((2, 0, 1), (3, 1, 1)):
            ok, _ = check_transition_rule(3, n, sz, a, b)
            require(ok, f"k=3 transition {(sz, a, b)} failed at n={n}")
    # k = 4 (n >= 5, m = 2n + 3 >= 13)
    for n in range(5, 60):
        for sz, a, b in ((2, 0, 1), (3, 1, 1)):
            ok, _ = check_transition_rule(4, n, sz, a, b)
            require(ok, f"k=4 transition {(sz, a, b)} failed at n={n}")
    # k = 5 (n >= 6, m = 2n + 4 >= 16) across all 9 rules' (|S|, a, b) shapes
    k5_shapes = sorted({(len(S), a, b) for S, a, b, _ in K7_NINE_RULES})
    for n in range(6, 60):
        for sz, a, b in k5_shapes:
            ok, _ = check_transition_rule(5, n, sz, a, b)
            require(ok, f"k=5 transition {(sz, a, b)} failed at n={n}")

    # 4D. {0, 1}-peeling Off-Diagonal-to-Diagonal Lifting for R_nn(n) <= 4n - 6 (n >= 5)
    peeling_pairs = 0
    for k in range(5, 45):
        for l in range(5, 45):
            m_kl = 2 * k + 2 * l - 6
            if k == 5:
                require(m_kl == 2 * l + 5 - 1, f"row r=5 boundary mismatch at l={l}")
            elif l == 5:
                require(m_kl == 2 * k + 5 - 1, f"col r=5 symmetry boundary mismatch at k={k}")
            else:
                require(m_kl >= 2, "m_kl < 2")
                require(m_kl - 2 == 2 * (k - 1) + 2 * l - 6, "false {0,1}-peel arithmetic mismatch")
                require(m_kl - 2 == 2 * k + 2 * (l - 1) - 6, "true {0,1}-peel arithmetic mismatch")
                require(k - 1 >= 5 and l - 1 >= 5, "peel dropped below r=5")
            if k == l:
                require(m_kl == 4 * k - 6, f"diagonal 4n-6 mismatch at n={k}")
            peeling_pairs += 1

    for n in range(1, 60):
        ub = max(3 * n - 1, 4 * n - 6)
        if n <= 5:
            require(ub == 3 * n - 1, f"max(3n-1, 4n-6) != 3n-1 at n={n}")
        if n >= 5:
            require(ub == 4 * n - 6, f"max(3n-1, 4n-6) != 4n-6 at n={n}")

    return {
        "pass": True,
        "k4_2pow10_boundary": k4_boundary_results,
        "k7_2pow21_9rule_certificate": {
            "rules_count": len(K7_NINE_RULES),
            "all_le_one_hole_prefixes": True,
            "max_b_minus_a": max(b - a for _, a, b, _ in K7_NINE_RULES),
            "complement_base5_31_of_31_covered": complement_base5_covered == 31,
            "forced_base5_total": 1 << 16,
            "false_m3_cases": false_m3_cases,
            "safe_rule_hits_on_1664_survivors": rule_hits,
            "uncovered_out_of_2097152": uncovered_forced,
        },
        "k7_table2_5cross_32768_partition": {
            "total_residual_colorings": sum(tab2_counts),
            "branch_counts": tab2_counts,
        },
        "arithmetic_transitions": {
            "rstar4_n_ge_5_checked_up_to": 59,
            "rstar5_n_ge_6_checked_up_to": 59,
            "unified_1_le_k_le_5_checked": True,
            "peeling_4n_minus_6_grid_pairs_checked": peeling_pairs,
        },
    }


# ---------------------------------------------------------------------------
# 5. Polarized Linear-Horizon Obstruction G_polar(n) (n = 3, 4, 5, 6)
# ---------------------------------------------------------------------------


def polar_coloring(n: int, u: int, v: int) -> bool:
    """Exact mirror of NonNestedMatching.Obstruction.polarColoring on Fin (3*n - 1)."""
    if u < n - 1 and v < 2 * n:
        return False
    if n - 1 <= u and 2 * n <= v:
        return True
    return (u + v) % 2 == 1


def audit_polar_instance(n: int, max_subset_size: int) -> dict:
    m = 3 * n - 1
    f_adj = [0] * m
    t_adj = [0] * m
    for u in range(m):
        for v in range(u + 1, m):
            if polar_coloring(n, u, v):
                t_adj[u] |= 1 << v
                t_adj[v] |= 1 << u
            else:
                f_adj[u] |= 1 << v
                f_adj[v] |= 1 << u

    # Check monochromatic K_{2n - 1}
    k_sz = 2 * n - 1
    mono_clique_found = False
    cliques_checked = 0
    for comb in itertools.combinations(range(m), k_sz):
        cliques_checked += 1
        cmask = 0
        for v in comb:
            cmask |= 1 << v
        if all(((f_adj[v] | (1 << v)) & cmask) == cmask for v in comb) or all(
            ((t_adj[v] | (1 << v)) & cmask) == cmask for v in comb
        ):
            mono_clique_found = True
            break

    # Check monochromatic K_{n - 1, 2n} (spanning since (n - 1) + 2n = 3n - 1 = m)
    all_mask = (1 << m) - 1
    mono_biclique_found = False
    bipartitions_checked = 0
    for part_a in itertools.combinations(range(m), n - 1):
        bipartitions_checked += 1
        amask = 0
        for u in part_a:
            amask |= 1 << u
        bmask = all_mask ^ amask
        if all((f_adj[u] & bmask) == bmask for u in part_a) or all(
            (t_adj[u] & bmask) == bmask for u in part_a
        ):
            mono_biclique_found = True
            break

    # Check subsets S of size 0 <= |S| <= max_subset_size
    subsets_checked = 0
    confinement_violations = 0
    two_ab_violations = 0
    reduction_hits = 0
    for sz in range(0, max_subset_size + 1):
        for S in itertools.combinations(range(m), sz):
            subsets_checked += 1
            se = safe_edges_exact(m, S)
            for u, v in se:
                if not (v < n - 1 or 2 * n <= u):
                    confinement_violations += 1
            f_se = [e for e in se if not polar_coloring(n, e[0], e[1])]
            t_se = [e for e in se if polar_coloring(n, e[0], e[1])]
            a, _ = max_nn_matching(f_se, m, sz // 2)
            b, _ = max_nn_matching(t_se, m, sz // 2)
            if 2 * (a + b) > sz:
                two_ab_violations += 1
            if sz >= 1 and min(a + 2 * b, 2 * a + b) >= sz:
                reduction_hits += 1

    return {
        "n": n,
        "m": m,
        "max_subset_size_checked": max_subset_size,
        "cliques_checked": cliques_checked,
        "has_mono_K_2n_minus_1": mono_clique_found,
        "bipartitions_checked": bipartitions_checked,
        "has_mono_K_n_minus_1_2n": mono_biclique_found,
        "subsets_checked": subsets_checked,
        "confinement_violations": confinement_violations,
        "two_mul_a_plus_b_gt_S_violations": two_ab_violations,
        "nonempty_safe_reduction_hits": reduction_hits,
    }


def fast_safe_edges_bitmask(m: int, smask: int) -> list[Edge]:
    """Bitmask evaluation of NonNestedMatching.Lifting.IsSafeEdge on Fin m."""
    comp = ((1 << m) - 1) ^ smask
    if comp.bit_count() < 2:
        pts = [i for i in range(m) if (smask >> i) & 1]
        return [(pts[i], pts[j]) for i in range(len(pts)) for j in range(i + 1, len(pts))]
    min_c = (comp & -comp).bit_length() - 1
    max_c = comp.bit_length() - 1
    if min_c == 0 and max_c == m - 1:
        return []
    pts = [i for i in range(m) if (smask >> i) & 1]
    out: list[Edge] = []
    for idx, u in enumerate(pts):
        for w in pts[idx + 1:]:
            if min_c < u and w < max_c:
                continue
            between = (comp >> (u + 1)) & ((1 << (w - u - 1)) - 1)
            if between.bit_count() < 2:
                out.append((u, w))
    return out


def check_polar_obstruction(include_polar_n67: bool = False) -> dict:
    per_n: dict[str, dict] = {}
    for n in (3, 4, 5, 6):
        res = audit_polar_instance(n, max_subset_size=n - 2)
        require(not res["has_mono_K_2n_minus_1"], f"G_polar({n}) has mono K_{{2n-1}}")
        require(not res["has_mono_K_n_minus_1_2n"], f"G_polar({n}) has mono K_{{n-1,2n}}")
        require(res["confinement_violations"] == 0, f"G_polar({n}) confinement failed below n-1")
        require(res["two_mul_a_plus_b_gt_S_violations"] == 0, f"G_polar({n}) 2(a+b)<=|S| failed")
        require(res["nonempty_safe_reduction_hits"] == 0, f"G_polar({n}) admitted reduction <= n-2")
        per_n[f"n={n}_m={3 * n - 1}"] = res

    # Remark 5.4(a) & (b): endpoint degree checks (n = 3..7), prefix S = {0..n} 2(a+b) > |S|
    # witness (n = 3..7), and exact first subset-size thresholds for n = 3, 4, 5.
    deg_checks: dict[str, dict] = {}
    for n in range(3, 8):
        m = 3 * n - 1
        deg_b0 = sum(1 for v in range(1, m) if polar_coloring(n, 0, v))
        deg_r_end = sum(1 for u in range(m - 1) if not polar_coloring(n, u, m - 1))
        require(
            deg_b0 == (n - 1) // 2 and deg_r_end == n // 2 and deg_b0 < n - 1 and deg_r_end < n - 1,
            f"endpoint degree formula mismatch at n={n}: {(deg_b0, deg_r_end)}",
        )
        pref = tuple(range(n + 1))
        se_p = safe_edges_exact(m, pref)
        ap, _ = max_nn_matching([e for e in se_p if not polar_coloring(n, e[0], e[1])], m)
        bp, _ = max_nn_matching([e for e in se_p if polar_coloring(n, e[0], e[1])], m)
        require(ap == (n + 1) // 2 and bp == 1 and 2 * (ap + bp) > n + 1, f"prefix n+1 witness failed at n={n}")
        deg_checks[str(n)] = {"deg_blue_0": deg_b0, "deg_red_last": deg_r_end, "prefix_n_plus_1_ab": [ap, bp]}

    first_thresholds: dict[str, dict] = {}
    expected_diag = {3: 4, 4: 7, 5: 8, 6: 11, 7: 12} if include_polar_n67 else {3: 4, 4: 7, 5: 8}
    for n in sorted(expected_diag):
        m = 3 * n - 1
        f_conf = f_2ab = f_diag = None
        for sz in range(1, expected_diag[n] + 1):
            for S in itertools.combinations(range(m), sz):
                if S[0] > 0 and S[-1] < m - 1 and m - sz >= 2:
                    continue
                sm = 0
                for x in S:
                    sm |= 1 << x
                se = fast_safe_edges_bitmask(m, sm)
                if not se:
                    continue
                if f_conf is None and any(not (v < n - 1 or 2 * n <= u) for u, v in se):
                    f_conf = sz
                af, _ = max_nn_matching([e for e in se if not polar_coloring(n, e[0], e[1])], m, n - 1)
                bt, _ = max_nn_matching([e for e in se if polar_coloring(n, e[0], e[1])], m, n - 1)
                if f_2ab is None and 2 * (af + bt) > sz:
                    f_2ab = sz
                if f_diag is None and 1 <= af <= n - 1 and 1 <= bt <= n - 1 and sz <= min(2 * af + bt, af + 2 * bt):
                    f_diag = sz
                if f_conf is not None and f_2ab is not None and f_diag is not None:
                    break
            if f_conf is not None and f_2ab is not None and f_diag is not None:
                break
        require(
            f_conf == n - 1 and f_2ab == n + 1 and f_diag == expected_diag[n],
            f"G_polar({n}) threshold mismatch: {(f_conf, f_2ab, f_diag)}",
        )
        first_thresholds[str(n)] = {"confinement_fail": f_conf, "two_ab_fail": f_2ab, "diag_reduction": f_diag}

    # Remark 5.4(c): K_11 8-blue-edge colouring across all 1,969 subsets 3 <= |S| <= 9.
    e_blue = {(2, 10), (3, 9), (3, 10), (4, 8), (5, 6), (5, 7), (5, 8), (6, 7)}
    k11_subsets = k11_qual = 0
    for sz in range(3, 10):
        for S in itertools.combinations(range(11), sz):
            k11_subsets += 1
            se = safe_edges_exact(11, S)
            af, _ = max_nn_matching([e for e in se if e not in e_blue], 11, 3)
            bt, _ = max_nn_matching([e for e in se if e in e_blue], 11, 3)
            if 1 <= af <= 3 and 1 <= bt <= 3 and sz <= min(2 * af + bt, af + 2 * bt):
                k11_qual += 1
    r_k7 = sum(
        1 for C in itertools.combinations(range(11), 7)
        if all((C[i], C[j]) not in e_blue for i in range(7) for j in range(i + 1, 7))
    )
    b_k7 = sum(
        1 for C in itertools.combinations(range(11), 7)
        if all((C[i], C[j]) in e_blue for i in range(7) for j in range(i + 1, 7))
    )
    r_k38 = sum(
        1 for L in itertools.combinations(range(11), 3)
        if all((min(u, v), max(u, v)) not in e_blue for u in L for v in range(11) if v not in set(L))
    )
    b_k38 = sum(
        1 for L in itertools.combinations(range(11), 3)
        if all((min(u, v), max(u, v)) in e_blue for u in L for v in range(11) if v not in set(L))
    )
    require(
        k11_subsets == 1969 and k11_qual == 0 and (r_k7, b_k7, r_k38, b_k38) == (0, 0, 0, 0),
        f"K_11 8-blue-edge check failed: {(k11_subsets, k11_qual, r_k7, b_k7, r_k38, b_k38)}",
    )

    return {
        "pass": True,
        "instances": per_n,
        "remark_5_4_degrees_and_prefix": deg_checks,
        "remark_5_4_first_thresholds_n_3_to_5": first_thresholds,
        "remark_5_4_k11_eight_blue": {
            "subsets_3_to_9_checked": k11_subsets,
            "qualifying_safe_reductions": k11_qual,
            "mono_K7_red_blue": [r_k7, b_k7],
            "spanning_K38_red_blue": [r_k38, b_k38],
        },
    }


# ---------------------------------------------------------------------------
# 6. Mandatory failing negative controls (--selfcheck)
# ---------------------------------------------------------------------------


def first_leaf_index(nodes: list[list]) -> int:
    for idx, nd in enumerate(nodes):
        if nd[0] == 0:
            return idx
    raise ValueError("No leaf found")


def run_negative_controls(certs: dict) -> dict:
    trees = certs["trees"]
    controls: dict[str, dict] = {}

    # Control 1a: Corrupt a leaf edge in (11, 4) Variant C to a valid matching with opposite-forced (9, 10)
    bad_11_unfixed = copy.deepcopy(trees["m11_n4_opp_variant_C_10_forced"])
    lid11 = first_leaf_index(bad_11_unfixed["nodes"])
    bad_11_unfixed["nodes"][lid11] = [0, False, [[0, 1], [2, 3], [4, 5], [9, 10]]]
    ok1a, reason1a, _ = verify_cert_tree_spec(bad_11_unfixed)
    require(
        not ok1a and reason1a == "leaf_edge_not_fixed",
        f"11_4 unfixed control missed: {ok1a}, {reason1a}",
    )
    controls["corrupt_11_4_leaf_unfixed_edge"] = {"rejected": not ok1a, "reason": reason1a}

    # Control 1b: Corrupt a leaf in (11, 4) Variant B to contain nested edges (0,3) & (1,2)
    bad_11_nested = copy.deepcopy(trees["m11_n4_opp_variant_B_12_forced"])
    lid11b = first_leaf_index(bad_11_nested["nodes"])
    bad_11_nested["nodes"][lid11b] = [0, False, [[0, 3], [1, 2], [4, 5], [6, 7]]]
    ok1b, reason1b, _ = verify_cert_tree_spec(bad_11_nested)
    require(
        not ok1b and reason1b == "leaf_not_nonnested_matching",
        f"11_4 nested control missed: {ok1b}, {reason1b}",
    )
    controls["corrupt_11_4_leaf_nested_matching"] = {"rejected": not ok1b, "reason": reason1b}

    # Control 2a: Corrupt a leaf edge in (14, 5) 630-leaf opposite-endpoint certificate
    bad_14_opp = copy.deepcopy(trees["m14_n5_opp_12_forced"])
    lid14 = first_leaf_index(bad_14_opp["nodes"])
    bad_14_opp["nodes"][lid14] = [0, False, [[0, 1], [2, 3], [4, 5], [6, 7], [12, 13]]]
    ok2a, reason2a, _ = verify_cert_tree_spec(bad_14_opp)
    require(
        not ok2a and reason2a == "leaf_edge_not_fixed",
        f"14_5 unfixed control missed: {ok2a}, {reason2a}",
    )
    controls["corrupt_14_5_opp_leaf_unfixed_edge"] = {"rejected": not ok2a, "reason": reason2a}

    # Control 2b: Corrupt a leaf in (14, 5) 35-leaf same-color certificate to nested edges
    bad_14_same = copy.deepcopy(trees["m14_n5_same_27_forced"])
    lid14s = first_leaf_index(bad_14_same["nodes"])
    bad_14_same["nodes"][lid14s] = [0, False, [[0, 3], [1, 2], [4, 5], [10, 12], [11, 13]]]
    ok2b, reason2b, _ = verify_cert_tree_spec(bad_14_same)
    require(
        not ok2b and reason2b == "leaf_not_nonnested_matching",
        f"14_5 nested control missed: {ok2b}, {reason2b}",
    )
    controls["corrupt_14_5_same_leaf_nested_matching"] = {"rejected": not ok2b, "reason": reason2b}

    # Control 3: Sub-threshold m = 3n - 2 (n = 1..5) rejected as HasMonoNonNestedMatching witness;
    # plus invalid diagonal transition (k, n) = (4, 4) and (5, 5) rejected.
    sub_threshold_rejected = True
    for n in range(1, 6):
        m_sub = 3 * n - 2
        avoids, info = check_cockayne_lorimer_single(m_sub, n, n)
        has_mono_on_cl = not avoids
        if has_mono_on_cl:
            sub_threshold_rejected = False
        require(not has_mono_on_cl, f"m = 3n - 2 = {m_sub} unexpectedly had mono M_{n}: {info}")
    ok_t44, _ = check_transition_rule(4, 4, 2, 0, 1)
    ok_t55, _ = check_transition_rule(5, 5, 5, 1, 2)
    require(not ok_t44 and not ok_t55, "invalid diagonal transitions (4,4)/(5,5) were not rejected")
    controls["sub_threshold_m_eq_3n_minus_2_and_diag_peel"] = {
        "rejected": sub_threshold_rejected and (not ok_t44) and (not ok_t55),
        "tested_m_values": [3 * n - 2 for n in range(1, 6)],
    }

    # Control 4: Horizon breach |S| = n = 3 (and |S| = n + 1 = 4) on G_polar(3) caught and rejected:
    # At |S| = n = 3, safe-edge confinement to A union C (isSafeEdge_polar_blocks) fails on 20
    # subset-edge pairs (e.g. S = [0, 1, 2], safe edge (0, 2) escapes A = {0, 1}).
    # At |S| = n + 1 = 4, 2*(a + b) <= |S| also fails (S = [0, 1, 2, 3] gives a = 2, b = 1 -> 6 > 4).
    gp3_sz3 = audit_polar_instance(3, max_subset_size=3)
    gp3_sz4 = audit_polar_instance(3, max_subset_size=4)
    require(
        gp3_sz3["confinement_violations"] > 0,
        "G_polar(3) at |S| = n = 3 did not trigger confinement failure",
    )
    require(
        gp3_sz4["two_mul_a_plus_b_gt_S_violations"] > 0 and gp3_sz4["nonempty_safe_reduction_hits"] > 0,
        "G_polar(3) at |S| = 4 did not trigger 2(a+b) <= |S| failure",
    )
    controls["gpolar3_horizon_breach_S_eq_n_and_n_plus_1"] = {
        "rejected_confinement_at_S_eq_n": gp3_sz3["confinement_violations"] > 0,
        "confinement_violations_up_to_S_eq_3": gp3_sz3["confinement_violations"],
        "rejected_2ab_bound_at_S_eq_4": gp3_sz4["two_mul_a_plus_b_gt_S_violations"] > 0,
        "two_ab_violations_up_to_S_eq_4": gp3_sz4["two_mul_a_plus_b_gt_S_violations"],
    }

    return {"pass": True, "all_corruptions_caught": True, "controls": controls}


def run_all(certs_path: Path, include_selfcheck: bool = True, include_polar_n67: bool = False) -> dict:
    t0 = time.perf_counter()
    certs = json.loads(certs_path.read_text(encoding="utf-8"))
    c1 = check_definitional_isomorphism()
    c2 = check_cockayne_lorimer_lower_bounds()
    c3 = check_decision_tree_certificates(certs)
    c4 = check_prefix_certificates_and_transitions()
    c5 = check_polar_obstruction(include_polar_n67=include_polar_n67)
    c6 = run_negative_controls(certs) if include_selfcheck else {"pass": True, "skipped": True}
    elapsed = round(time.perf_counter() - t0, 4)
    return {
        "pass": all(x["pass"] for x in (c1, c2, c3, c4, c5, c6)),
        "elapsed_sec": elapsed,
        "definitional_isomorphism": c1,
        "cockayne_lorimer_lower_bounds": c2,
        "decision_tree_certificates": c3,
        "prefix_certificates_and_transitions": c4,
        "polar_linear_horizon_obstruction": c5,
        "negative_controls": c6,
    }


def main(argv: list[str] | None = None) -> int:
    parser = argparse.ArgumentParser(
        description="Standalone pure-stdlib verifier for NonNestedMatching Ramsey theorems."
    )
    parser.add_argument(
        "--certs",
        type=Path,
        default=Path(__file__).resolve().with_name("certificates.json"),
        help="Path to pure-matching decision-tree certificates JSON.",
    )
    parser.add_argument(
        "--json",
        action="store_true",
        help="Emit full verification report as JSON to stdout.",
    )
    parser.add_argument(
        "--selfcheck",
        action="store_true",
        help="Run all positive checks and mandatory failing negative controls.",
    )
    parser.add_argument(
        "--polar-n67",
        action="store_true",
        help="Extend exact G_polar(n) subset-size threshold verification from n = 3..5 to n = 3..7 (~25s).",
    )
    parser.add_argument(
        "--out",
        type=Path,
        default=None,
        help="Optional path to save the JSON verification report.",
    )
    args = parser.parse_args(argv)
    report = run_all(args.certs, include_selfcheck=True, include_polar_n67=args.polar_n67)

    if args.out is not None:
        args.out.parent.mkdir(parents=True, exist_ok=True)
        args.out.write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")

    if args.json:
        print(json.dumps(report, indent=2))
    else:
        print(
            f"PASS (elapsed {report['elapsed_sec']}s): "
            f"isomorphism={report['definitional_isomorphism']['subsets_checked']} subsets, "
            f"CL_lower_bounds={report['cockayne_lorimer_lower_bounds']['triples_verified']} triples, "
            f"trees=7 (max 630 leaves), "
            f"K4=1024/1024, K7=2097152/2097152, "
            f"G_polar=n in {{3,4,5,6}}, "
            f"negative_controls={len(report['negative_controls']['controls'])}/6 caught."
        )
    return 0 if report["pass"] else 1


if __name__ == "__main__":
    sys.exit(main())
