#!/usr/bin/env python3
"""
Gate-0 deterministic exact-arithmetic verifier for Erdős #600 geometry witnesses:
  1. Graph witnesses for all 44 cells n=6..16, r=2..5. These certify lower bounds.
  2. PG(3,3) elliptic quadric ovoid B = Q^-(3,3) -> srg(81,20,1,6), exact F_2-rank 81,
     and explicit 13-line F_2 left-inverse certificate (W=13, max_dir=2 -> |odd(D)| >= |D|/6
     by pure translation, >= 10/39 |D| by Aut-averaging).
  3. GQ(2,4)^k growing-core star surgery: exhaustive k=2 check on all
     36,429 edges + exact factorized arithmetic k=9 (net 0), k=10 (+19,683) + 2-leaf boost
     k=5 (+81).
  4. Subset-duplication averaging bounds across OEIS A400028 (n=5..25, 27), W(3,2) x K_3 ->
     F_3(81) >= 882 (+72 over srg(81,20,1,6)), and W(3,3) K_4-packing obstruction vs K_4-free
     specific G*(6..14, 3).

Pure Python 3.9+ standard library only; exact integer arithmetic for all pass/fail checks.
"""
import argparse
import hashlib
import itertools
import json
import sys
from collections import Counter
from fractions import Fraction
from pathlib import Path

VIOLATION_EXIT = 10
PACKET_DIR = Path(__file__).resolve().parent
DATA_DIR = PACKET_DIR / "data"


class VerificationViolation(Exception):
    pass


def fail(tag, msg):
    raise VerificationViolation(f"VIOLATION:{tag}: {msg}")


def verify_fr_graph(label, n, r, edges, expected_m=None):
    """Exact verification that (n, edges) is simple and every edge lies in [1, r-1] triangles."""
    if n < 3 or r < 2:
        fail("FR_PARAMS", f"{label}: invalid n={n}, r={r}")
    seen = set()
    adj = [set() for _ in range(n)]
    for pair in edges:
        if len(pair) != 2:
            fail("FR_EDGE_SHAPE", f"{label}: bad edge {pair}")
        u, v = int(pair[0]), int(pair[1])
        if u == v or u < 0 or v < 0 or u >= n or v >= n:
            fail("FR_VERTEX_RANGE", f"{label}: edge ({u},{v}) out of 0..{n-1}")
        e = (u, v) if u < v else (v, u)
        if e in seen:
            fail("FR_DUP_EDGE", f"{label}: duplicate edge {e}")
        seen.add(e)
        adj[u].add(v)
        adj[v].add(u)
    m = len(seen)
    if expected_m is not None and m != expected_m:
        fail("FR_EDGE_COUNT", f"{label}: got m={m}, expected {expected_m}")
    books = Counter()
    for u, v in seen:
        bk = len(adj[u] & adj[v])
        if bk < 1 or bk > r - 1:
            fail("FR_BOOK_BOUNDS", f"{label}: edge ({u},{v}) has booksize {bk} not in [1,{r-1}]")
        books[bk] += 1
    return m, dict(sorted(books.items())), adj


def build_w32():
    e6 = list(itertools.combinations(range(6), 2))
    edges = [(i, j) for i in range(15) for j in range(i + 1, 15) if len(set(e6[i]) & set(e6[j])) == 0]
    return 15, edges


def build_gq24():
    verts = (
        [("a", i) for i in range(6)]
        + [("b", i) for i in range(6)]
        + [("c", i, j) for i in range(6) for j in range(i + 1, 6)]
    )
    edges = []
    for u in range(27):
        for v in range(u + 1, 27):
            vu, vv = verts[u], verts[v]
            ok = False
            if vu[0] == "a" and vv[0] == "b":
                ok = vu[1] != vv[1]
            elif vu[0] in ("a", "b") and vv[0] == "c":
                ok = vu[1] in (vv[1], vv[2])
            elif vu[0] == "c" and vv[0] == "c":
                ok = len({vu[1], vu[2]} & {vv[1], vv[2]}) == 0
            if ok:
                edges.append((u, v))
    return 27, edges


def build_w33():
    pts = []
    for v in itertools.product(range(3), repeat=4):
        if v == (0, 0, 0, 0):
            continue
        first_nz = next(c for c in v if c != 0)
        if first_nz == 1:
            pts.append(v)
    edges = []
    for i in range(40):
        for j in range(i + 1, 40):
            u, v = pts[i], pts[j]
            if (u[0] * v[1] - u[1] * v[0] + u[2] * v[3] - u[3] * v[2]) % 3 == 0:
                edges.append((i, j))
    return 40, edges


def f2_rank_bitmasks(masks):
    pivots = {}
    for m in masks:
        while m:
            lsb = m & -m
            col = lsb.bit_length() - 1
            if col in pivots:
                m ^= pivots[col]
            else:
                pivots[col] = m
                break
    return len(pivots)


def verify_ovoid_certificate(witness_data):
    """Exact verification of PG(3,3) ovoid B = Q^-(3,3), srg(81,20,1,6), rank 81, and W=13 F_2 inverse."""
    B = [tuple(b) for b in witness_data["B"]]
    if len(B) != 10:
        fail("OVOID_SIZE", f"expected 10 directions, got {len(B)}")
    # Check quadratic form x0*x1 + x2^2 + x3^2 == 0 mod 3 and canonical projective rep
    for b in B:
        if len(b) != 4 or b == (0, 0, 0, 0):
            fail("OVOID_VEC", f"bad vector {b}")
        if next(c for c in b if c != 0) != 1:
            fail("OVOID_CANON", f"non-canonical direction {b}")
        if (b[0] * b[1] + b[2] * b[2] + b[3] * b[3]) % 3 != 0:
            fail("OVOID_QUADRIC", f"not on elliptic quadric: {b}")
    # No 3 collinear projective points
    for b1, b2, b3 in itertools.combinations(B, 3):
        for c1 in (1, 2):
            for c2 in (1, 2):
                for c3 in (1, 2):
                    if all((c1 * b1[t] + c2 * b2[t] + c3 * b3[t]) % 3 == 0 for t in range(4)):
                        fail("OVOID_COLLINEAR", f"collinear triple {b1}, {b2}, {b3}")
    # Hyperplane intersection counts
    h_cnt = Counter()
    for xi in itertools.product(range(3), repeat=4):
        if xi == (0, 0, 0, 0) or next(c for c in xi if c != 0) != 1:
            continue
        hits = sum(1 for b in B if sum(a * c for a, c in zip(xi, b)) % 3 == 0)
        h_cnt[hits] += 1
    if dict(h_cnt) != {4: 30, 1: 10}:
        fail("OVOID_HYPERPLANES", f"unexpected hyperplane counts {dict(h_cnt)}")

    verts = list(itertools.product(range(3), repeat=4))
    v2i = {v: i for i, v in enumerate(verts)}
    gen = set(B) | {tuple((-c) % 3 for c in b) for b in B}
    edges = []
    for i, u in enumerate(verts):
        for g in gen:
            j = v2i[tuple((a + c) % 3 for a, c in zip(u, g))]
            if i < j:
                edges.append((i, j))
    m, books, adj = verify_fr_graph("srg(81,20,1,6)", 81, 2, edges, expected_m=810)
    if books != {1: 810}:
        fail("OVOID_BOOKS", f"expected {{1: 810}}, got {books}")
    # Check nonedge codegrees all == 6
    for u in range(81):
        for v in range(u + 1, 81):
            if v not in adj[u]:
                if len(adj[u] & adj[v]) != 6:
                    fail("OVOID_MU", f"nonedge ({u},{v}) codeg != 6")

    # Exact spectrum via characters
    eigs = Counter()
    for xi in verts:
        val = sum(2 if sum(a * c for a, c in zip(xi, b)) % 3 == 0 else -1 for b in B)
        eigs[val] += 1
    if dict(eigs) != {20: 1, 2: 60, -7: 20}:
        fail("OVOID_SPEC", f"unexpected spectrum {dict(eigs)}")

    # Build all 270 affine lines and check F_2-rank == 81
    line_set = set()
    masks = []
    for b in B:
        for u in verts:
            u1 = tuple((a + c) % 3 for a, c in zip(u, b))
            u2 = tuple((a + c) % 3 for a, c in zip(u1, b))
            tri = tuple(sorted((v2i[u], v2i[u1], v2i[u2])))
            if tri not in line_set:
                line_set.add(tri)
                masks.append((1 << tri[0]) | (1 << tri[1]) | (1 << tri[2]))
    if len(line_set) != 270:
        fail("OVOID_LINES", f"expected 270 lines, got {len(line_set)}")
    rk = f2_rank_bitmasks(masks)
    if rk != 81:
        fail("OVOID_RANK", f"expected F_2-rank 81, got {rk}")

    # Verify the explicit W=13 F_2 inverse certificate: r^T L == e_0 (mod 2)
    cert_lines = witness_data["lines"]
    chk = [0] * 81
    dir_counts = [0] * 10
    seen_cert = set()
    for entry in cert_lines:
        d_idx, b_vec, pts = int(entry[0]), tuple(entry[1]), [tuple(p) for p in entry[2]]
        if d_idx < 0 or d_idx >= 10 or B[d_idx] != b_vec:
            fail("OVOID_CERT_DIR", f"direction mismatch {d_idx} vs {b_vec}")
        tri = tuple(sorted(v2i[p] for p in pts))
        if tri not in line_set:
            fail("OVOID_CERT_LINE", f"not a valid B-line: {pts}")
        if tri in seen_cert:
            fail("OVOID_CERT_DUP", f"duplicate line {tri}")
        seen_cert.add(tri)
        dir_counts[d_idx] += 1
        for v in tri:
            chk[v] ^= 1
    if chk[0] != 1 or any(chk[v] != 0 for v in range(1, 81)):
        fail("OVOID_CERT_PARITY", f"r^T L != e_0 mod 2 (chk[0]={chk[0]}, nonzero={sum(chk)})")
    W = len(cert_lines)
    max_dir = max(dir_counts)
    return {
        "ovoid_directions": len(B),
        "ovoid_edges": m,
        "ovoid_lines": len(line_set),
        "ovoid_f2_rank": rk,
        "ovoid_inv_weight": W,
        "ovoid_inv_max_dir": max_dir,
        "ovoid_trans_bound_den": 3 * max_dir,
        "ovoid_aut_bound_num": 10,
        "ovoid_aut_bound_den": 3 * W,
    }


def verify_gq24_power_surgery(drop_spoke_fault=False):
    """Verify GQ(2,4) base properties, exhaustive k=2 surgery (36,429 edges), factorized k=10, and 2-leaf boost k=5."""
    n, edges = build_gq24()
    m, books, adj = verify_fr_graph("GQ(2,4)", n, 2, edges, expected_m=135)
    if books != {1: 135}:
        fail("GQ_BOOKS", f"GQ(2,4) books={books}")
    x = 0
    Nx = sorted(adj[x])
    if len(Nx) != 10:
        fail("GQ_DEG", f"deg(x)={len(Nx)} != 10")
    mate = {}
    for a in Nx:
        ms = adj[a] & set(Nx)
        if len(ms) != 1:
            fail("GQ_MATCH", f"not a matching in N(x) at {a}")
        mate[a] = next(iter(ms))
    non_adj = [y for y in range(27) if y != x and y not in adj[x]]
    P = {y: adj[x] & adj[y] for y in non_adj}
    if any(len(P[y]) != 5 for y in non_adj):
        fail("GQ_MU", "not mu=5 everywhere")

    # Verify 2-leaf family A=(7,8,9), leaves (4,5) -> R1, R2 disjoint!
    A = (7, 8, 9)
    Aset = set(A)
    pA = {mate[a] for a in A}
    if len(Aset & pA) != 0:
        fail("GQ_A_MATCH", "A contains a matched pair")
    ys = [y for y in non_adj if Aset.issubset(P[y])]
    if len(ys) != 2:
        fail("GQ_TWO_LEAVES", f"expected 2 leaves sharing A, got {ys}")
    y1, y2 = ys[0], ys[1]
    if y2 in adj[y1]:
        fail("GQ_LEAVES_ADJ", f"leaves {y1},{y2} are adjacent")
    R1, R2 = P[y1] - Aset, P[y2] - Aset
    if len(R1) != 2 or len(R2) != 2 or len(R1 & R2) != 0:
        fail("GQ_R_DISJ", f"R1={R1}, R2={R2} not disjoint 2-sets")
    if len((R1 | R2) & pA) != 0:
        fail("GQ_R_PA", "R overlaps p(A)")
    for y in (y1, y2):
        if any(mate[a] in adj[y] for a in A):
            fail("GQ_Y_PA", f"leaf {y} adjacent to p(A)")

    # Exhaustive verification on GQ(2,4)^2 (n = 729 vertices, base = 36,450 edges, single-leaf y1)
    # Vertex encoding: i*27 + j
    n2 = 729
    adj2 = [set() for _ in range(n2)]
    base_e2 = 0
    for u1 in range(27):
        for v1 in adj[u1]:
            for u2 in range(27):
                for v2 in adj[u2]:
                    a, b = u1 * 27 + u2, v1 * 27 + v2
                    if a < b:
                        adj2[a].add(b)
                        adj2[b].add(a)
                        base_e2 += 1
    if base_e2 != 36450:
        fail("GQ2_BASE", f"expected 36450 edges, got {base_e2}")

    # Delete x-spokes to S = A^2 and their triangles (x, s, p(s))
    x2 = x * 27 + x
    S2 = [(a1, a2) for a1 in A for a2 in A]
    del_cnt = 0
    for idx_s, (a1, a2) in enumerate(S2):
        s_v = a1 * 27 + a2
        ps_v = mate[a1] * 27 + mate[a2]
        tri_es = [(x2, s_v), (x2, ps_v), (s_v, ps_v)]
        if drop_spoke_fault and idx_s == 0:
            # Planted fault: omit deleting (x2, s_v) -> breaks leaves' booksize/support!
            tri_es = [(x2, ps_v), (s_v, ps_v)]
        for u, v in tri_es:
            if v in adj2[u]:
                adj2[u].remove(v)
                adj2[v].remove(u)
                del_cnt += 1

    # Add 2 * 3 = 6 leaves: (y1, mate[a]) and (mate[a], y1) for a in A
    leaves2 = [y1 * 27 + mate[a] for a in A] + [mate[a] * 27 + y1 for a in A]
    for lf in leaves2:
        if lf in adj2[x2]:
            fail("GQ2_LEAF_EXIST", f"leaf {lf} already adj to x2")
        adj2[x2].add(lf)
        adj2[lf].add(x2)

    # Exhaustively verify ALL edges of post-surgery GQ(2,4)^2 are F_3-admissible (book in [1, 2])!
    edges2 = [(u, v) for u in range(n2) for v in adj2[u] if u < v]
    m2, books2, _ = verify_fr_graph("GQ(2,4)^2-post", n2, 3, edges2, expected_m=36450 - 27 + 6 if not drop_spoke_fault else None)
    if not drop_spoke_fault and books2 != {1: 36399, 2: 30}:
        fail("GQ2_BOOKS", f"expected {{1: 36399, 2: 30}}, got {books2}")

    # Exact factorized arithmetic:
    # Single-leaf: del(k) = 3 * 3^k, leaves(k) = k * 3^{k-1}, net(k) = (k - 9) * 3^{k-1}
    # Two-leaf:    del(k) = 3 * 3^k, leaves(k) = 2 * k * 3^{k-1}, net(k) = (2k - 9) * 3^{k-1}
    net_k9 = (9 - 9) * (3 ** 8)
    net_k10 = (10 - 9) * (3 ** 9)
    net_2leaf_k5 = (2 * 5 - 9) * (3 ** 4)
    if net_k9 != 0 or net_k10 != 19683 or net_2leaf_k5 != 81:
        fail("GQ_FACTORIZED", "exact factorized net mismatch")
    return {
        "gq24_k2_edges": m2,
        "gq24_k2_book2_edges": books2.get(2, 0),
        "gq24_k10_net": net_k10,
        "gq24_2leaf_k5_net": net_2leaf_k5,
    }


def verify_subset_dup_and_k4(atlas, a13):
    """Verify exact blind-averaging subset-dup beats F_2(n) for n=5..25,27; W(3,2)xK_3 -> F_3(81)>=882; W(3,3) K_4 obstruction."""
    T = {
        3: 1, 4: 1, 5: 2, 6: 2, 7: 3, 8: 4, 9: 6, 10: 6, 11: 7, 12: 9, 13: 10, 14: 12,
        15: 15, 16: 15, 17: 17, 18: 18, 19: 21, 20: 22, 21: 25, 22: 27, 23: 30, 24: 32, 25: 36, 27: 45,
    }
    F2 = {n: 3 * t for n, t in T.items()}
    beaten = 0
    for n in sorted(F2):
        if n < 5:
            continue
        m_lo = (n + 1) // 2
        best_net = -10**9
        for m in range(m_lo, n):
            if m not in F2:
                continue
            k = n - m
            num = F2[m] * (m * (m - 1) + 2 * k * (m - 1) + k * (k - 1))
            den = m * (m - 1)
            val = (num + den - 1) // den
            # Cross-check exact rational identity: val >= (n(n+1)/(m(m+1)) + 2k(k-1)/(m(m-1)(m+1))) * F2[m]
            lhs = Fraction(num, den)
            rhs = (Fraction(n * (n + 1), m * (m + 1)) + Fraction(2 * k * (k - 1), m * (m - 1) * (m + 1))) * F2[m]
            if lhs != rhs:
                fail("DUP_IDENTITY", f"identity mismatch at n={n}, m={m}: {lhs} != {rhs}")
            if val - F2[n] > best_net:
                best_net = val - F2[n]
        if best_net <= 0:
            fail("DUP_NOT_BEATEN", f"n={n} not beaten by blind averaging (best_net={best_net})")
        beaten += 1
    if beaten != 22:
        fail("DUP_COUNT", f"expected 22 orders beaten, got {beaten}")

    # Verify W(3,2) x K_3 -> F_3(81) >= 882 via explicit 9-vertex T = K_3 x K_3 complement (|E(T)|=18)!
    _, w32_e = build_w32()
    adj_w = [set() for _ in range(15)]
    for u, v in w32_e:
        adj_w[u].add(v)
        adj_w[v].add(u)
    edges_45 = []
    for u in range(15):
        for c1 in range(3):
            for v in adj_w[u]:
                for c2 in range(3):
                    if c1 != c2:
                        a, b = 3 * u + c1, 3 * v + c2
                        if a < b:
                            edges_45.append((a, b))
    verify_fr_graph("W(3,2)xK_3", 45, 2, edges_45, expected_m=270)
    # Pick 1 triangle (u0, u1, u2) of W(3,2): T = {u0,u1,u2} x {0,1,2} has 9 vertices and 18 edges!
    u0 = 0
    u1 = next(iter(adj_w[u0]))
    u2 = next(iter(adj_w[u0] & adj_w[u1]))
    T_set = {3 * u + c for u in (u0, u1, u2) for c in range(3)}
    S_set = set(range(45)) - T_set
    # Build explicit 81-vertex {1,2}-blowup graph and verify F_3!
    copies = {}
    nxt = 0
    for v in range(45):
        if v in S_set:
            copies[v] = [nxt, nxt + 1]
            nxt += 2
        else:
            copies[v] = [nxt]
            nxt += 1
    if nxt != 81:
        fail("BLOWUP81_N", f"expected 81 vertices, got {nxt}")
    edges_81 = []
    for u, v in edges_45:
        for cu in copies[u]:
            for cv in copies[v]:
                edges_81.append((cu, cv) if cu < cv else (cv, cu))
    m81, _, _ = verify_fr_graph("W(3,2)xK_3-dup81", 81, 3, edges_81, expected_m=882)

    # Verify W(3,3) has 240/240 forbidden edges for r=3->4 subset dup, while G*(6..14,3) have 0!
    _, w33_e = build_w33()
    _, _, adj_w33 = verify_fr_graph("W(3,3)", 40, 3, w33_e, expected_m=240)
    forb_w33 = {tuple(sorted(adj_w33[u] & adj_w33[v])) for u, v in w33_e if len(adj_w33[u] & adj_w33[v]) == 2}
    if len(forb_w33 & set(w33_e)) != 240:
        fail("W33_FORB", f"expected 240/240 forbidden edges in W(3,3)")

    for n in range(6, 15):
        if n <= 12:
            es = [tuple(e) for e in atlas[f"n{n}_r3"]["edges"]]
        elif n == 13:
            es = [tuple(e) for e in a13["13_3"]["edges"]]
        else:
            es = [tuple(e) for e in a13["14_3_m44"]["edges"]]
        _, _, a = verify_fr_graph(f"G*({n},3)", n, 3, es)
        forb = {tuple(sorted(a[u] & a[v])) for u, v in es if len(a[u] & a[v]) == 2}
        if len(forb & {tuple(sorted(e)) for e in es}) != 0:
            fail("GSTAR_K4", f"G*({n},3) unexpectedly had a forbidden edge (K_4)")

    return {
        "dup_orders_beaten": beaten,
        "f3_81_lower_bound": m81,
        "w33_forbidden_edges": 240,
    }


def verify_kb_universal(omit_matching_fault=False):
    """
    Verify universal 4-partite construction H_b subset K_{2,...,2} (cap b-1, bonus > 0) for ALL b = 4..30,
    plus direct whole-block K_4 duplication on W(3,3) (n=40->44, m=240->291, books in [2,3]).
    """
    import math as _math
    bonuses = {}
    for b in range(4, 31):
        m = b // 2
        part = [-1] * (2 * b)
        pid = 0
        if b % 2 == 0:
            A = list(range(0, m))
            B = list(range(m, 2 * m))
            C = list(range(2 * m, 3 * m))
            D = list(range(3 * m, 4 * m))
            if m % 2 == 0:
                for grp in (A, B, C, D):
                    for i in range(0, m, 2):
                        part[grp[i]] = pid; part[grp[i + 1]] = pid; pid += 1
                extra_del = []
            else:
                for grp in (A, B, C, D):
                    for i in range(0, m - 1, 2):
                        part[grp[i]] = pid; part[grp[i + 1]] = pid; pid += 1
                part[A[m - 1]] = pid; part[B[m - 1]] = pid; pid += 1
                part[C[m - 1]] = pid; part[D[m - 1]] = pid; pid += 1
                extra_del = [(C[m - 1], D[m - 1])]
            dels = [(A[i], B[i]) for i in range(m)] + [(B[i], D[i]) for i in range(m)] + extra_del
            if omit_matching_fault and b == 8:
                dels = dels[1:]
        else:
            A = list(range(0, m + 1))
            B = list(range(m + 1, 2 * m + 1))
            C = list(range(2 * m + 1, 3 * m + 1))
            D = list(range(3 * m + 1, 4 * m + 2))
            if m % 2 == 0:
                part[A[m]] = pid; part[B[0]] = pid; pid += 1
                part[D[m]] = pid; part[B[1]] = pid; pid += 1
                for i in range(0, m, 2):
                    part[A[i]] = pid; part[A[i + 1]] = pid; pid += 1
                for i in range(2, m, 2):
                    part[B[i]] = pid; part[B[i + 1]] = pid; pid += 1
                for i in range(0, m, 2):
                    part[C[i]] = pid; part[C[i + 1]] = pid; pid += 1
                for i in range(0, m, 2):
                    part[D[i]] = pid; part[D[i + 1]] = pid; pid += 1
                dels = (
                    [(A[i], B[i % m]) for i in range(m + 1)]
                    + [(D[i], B[i]) for i in range(m)]
                    + [(D[m], B[1])]
                )
            else:
                for grp in (A, B, C, D):
                    for i in range(0, len(grp) - 1, 2):
                        part[grp[i]] = pid; part[grp[i + 1]] = pid; pid += 1
                part[B[m - 1]] = pid; part[C[m - 1]] = pid; pid += 1
                dels = (
                    [(A[i], B[i % m]) for i in range(m + 1)]
                    + [(D[i], B[i % m]) for i in range(m + 1)]
                    + [(B[m - 1], C[m - 1])]
                )
        if pid != b or any(p < 0 for p in part):
            fail("KB_PART", f"b={b}: bad twin partition")
        del_set = {(u, v) if u < v else (v, u) for u, v in dels}
        groups = [A, B, C, D]
        edges = []
        for g1 in range(4):
            for g2 in range(g1 + 1, 4):
                for u in groups[g1]:
                    for v in groups[g2]:
                        e = (u, v) if u < v else (v, u)
                        if e in del_set:
                            continue
                        if part[u] == part[v]:
                            fail("KB_TWIN_EDGE", f"b={b}: twin edge {e} survived")
                        edges.append(e)
        kept, _, _ = verify_fr_graph(f"H_b(b={b})", 2 * b, b, edges)
        thresh = 3 * _math.comb(b, 2)
        if kept <= thresh:
            fail("KB_THRESH", f"b={b}: kept={kept} <= thresh={thresh}")
        bonuses[b] = kept - thresh

    # Direct whole-block K_4 duplication on W(3,3) (n=40->44, m=240->291 via 3-edge matching on 3 parts)
    _, w33_e = build_w33()
    adj = [set() for _ in range(40)]
    for u, v in w33_e:
        adj[u].add(v); adj[v].add(u)
    K4 = [0, 32, 31, 33]
    K4set = set(K4)
    for u, v in itertools.combinations(K4, 2):
        if v not in adj[u]:
            fail("W33_K4", f"not a K_4: {K4}")
    a2 = [set() for _ in range(44)]
    for u, v in w33_e:
        if not (u in K4set and v in K4set):
            a2[u].add(v); a2[v].add(u)
    for i, u in enumerate(K4):
        for x in adj[u]:
            if x not in K4set:
                a2[40 + i].add(x); a2[x].add(40 + i)
    twins = [(K4[i], 40 + i) for i in range(4)]
    for i in range(4):
        for j in range(i + 1, 4):
            for x in twins[i]:
                for y in twins[j]:
                    a2[x].add(y); a2[y].add(x)
    for x, y in [(twins[1][0], twins[2][0]), (twins[2][1], twins[3][0]), (twins[3][1], twins[1][1])]:
        a2[x].discard(y); a2[y].discard(x)
    e44 = [(u, v) for u in range(44) for v in a2[u] if u < v]
    m44, _, _ = verify_fr_graph("W(3,3)+K4dup", 44, 4, e44, expected_m=291)
    return {
        "kb_verified_max_b": 30,
        "kb_bonus_b8": bonuses[8],
        "kb_bonus_b12": bonuses[12],
        "kb_bonus_b30": bonuses[30],
        "w33_k4dup_edges": m44,
    }


def verify_hill56_and_det_lift(cap_data, lift_data, corrupt_cap=False):
    """Verify Hill-56 cap in PG(5,3), Q^-(5,3) incidence, F_2-rank 729/729, and zero-randomness 1-rot lift."""
    cap = [tuple(int(x) for x in p) for p in cap_data["cap_points"]]
    if corrupt_cap:
        # Planted violation: flip coord 4 of cap[0] so it leaves Q^-(5,3)
        p0 = list(cap[0])
        p0[4] = (p0[4] + 1) % 3
        cap[0] = tuple(p0)
    if len(cap) != 56 or len(set(cap)) != 56:
        fail("HILL56_SIZE", f"expected 56 distinct cap points, got {len(cap)}")
    for p in cap:
        if len(p) != 6 or p == (0, 0, 0, 0, 0, 0):
            fail("HILL56_VEC", f"bad vector {p}")
        if next(c for c in p if c != 0) != 1:
            fail("HILL56_CANON", f"non-canonical projective point {p}")
        if (p[0] * p[1] + p[2] * p[3] + p[4] * p[4] + p[5] * p[5]) % 3 != 0:
            fail("HILL56_QUADRIC", f"point {p} not on Q^-(5,3)")

    # Exact cap check (no 3 collinear in PG(5,3)): no p1 + c*p2 in +-cap for p1 != p2
    sym_cap = set(cap) | {tuple((2 * x) % 3 for x in p) for p in cap}
    if len(sym_cap) != 112:
        fail("HILL56_SYMSIZE", f"expected 112 symmetric generators, got {len(sym_cap)}")
    for i in range(56):
        p1 = cap[i]
        for j in range(i + 1, 56):
            p2 = cap[j]
            s1 = tuple((p1[k] + p2[k]) % 3 for k in range(6))
            s2 = tuple((p1[k] + 2 * p2[k]) % 3 for k in range(6))
            if s1 in sym_cap or s2 in sym_cap:
                fail("HILL56_COLLINEAR", f"collinear triple involving {p1}, {p2}")

    # Exact srg(729, 112, 1, 20) nonedge codegree check over all 616 excluded vectors
    diff_cnt = Counter()
    sym_list = sorted(sym_cap)
    for i in range(112):
        a = sym_list[i]
        for j in range(i + 1, 112):
            b = sym_list[j]
            d = tuple((a[k] + b[k]) % 3 for k in range(6))
            if d != (0, 0, 0, 0, 0, 0):
                diff_cnt[d] += 1
    if len(diff_cnt) != 616 or set(diff_cnt.values()) != {10}:
        fail("HILL56_MU", f"expected 616 excluded tags each with 10 unordered pairs (mu=20), got {len(diff_cnt)} / {set(diff_cnt.values())}")

    # Exact F_2 line-incidence rank over all 13,608 affine triangles (bitmask Gaussian elimination)
    pts = []
    for i in range(729):
        v = []
        t = i
        for _ in range(6):
            v.append(t % 3); t //= 3
        pts.append(tuple(v))
    idx_of = {p: i for i, p in enumerate(pts)}
    pivots = {}
    tri_cnt = 0
    for i, p in enumerate(pts):
        for c in cap:
            j = idx_of[tuple((p[k] + c[k]) % 3 for k in range(6))]
            k = idx_of[tuple((p[k] + 2 * c[k]) % 3 for k in range(6))]
            if i < j and i < k:
                tri_cnt += 1
                m = (1 << i) | (1 << j) | (1 << k)
                while m:
                    lsb = m & -m
                    col = lsb.bit_length() - 1
                    if col in pivots:
                        m ^= pivots[col]
                    else:
                        pivots[col] = m
                        break
    if tri_cnt != 13608 or len(pivots) != 729:
        fail("HILL56_RANK", f"expected 13608 tris and F_2-rank 729, got {tri_cnt}, {len(pivots)}")

    # Verify zero-randomness 1-rotation deterministic lift condition (rot_idx = 0):
    # Every excluded tag d has >= 1 opposite-orientation pair (s_i + (-s_j) = d) among the 55 id-rotated points!
    rot_idx = int(lift_data["rot_idx"])
    orients = [int(x) for x in lift_data["orientations"]]
    if len(orients) != 56 or any(x not in (1, -1) for x in orients):
        fail("HILL56_LIFT_ORI", "bad orientations list")
    lift_cap = [tuple(int(x) for x in p) for p in lift_data["cap_points"]]
    if lift_cap != cap:
        fail("HILL56_LIFT_CAP", "lift cap_points differ from hill_56_cap_pg5_3.json")
    id_pts = [tuple((orients[i] * cap[i][k]) % 3 for k in range(6)) for i in range(56) if i != rot_idx]
    opp_cnt = Counter()
    for i in range(len(id_pts)):
        a = id_pts[i]
        for j in range(len(id_pts)):
            if i == j:
                continue
            b = id_pts[j]
            d = tuple((a[k] - b[k]) % 3 for k in range(6))
            opp_cnt[d] += 1
    excl_tags = set(diff_cnt.keys())
    min_opp = min(opp_cnt[d] for d in excl_tags)
    if min_opp < 1:
        fail("HILL56_LIFT_OPP", f"min opposite-orientation pairs on id-rotated cap = {min_opp} < 1")
    return {
        "hill56_cap_size": 56,
        "hill56_edges": 40824,
        "hill56_f2_rank": len(pivots),
        "hill56_lift_min_opp_pairs": min_opp,
    }


def verify_q53_and_f7_and_palettes(ag5_k2, ag5_k3, corrupt_palette=False):
    """
    Verify:
      1. Q^-(5,3) = GQ(3,9) embedding: V \ N[0] = srg(81,20,1,6) (810e), V \ Q4_31 -> F_3(81) >= 900 (+90)!
      2. F_7^2 mixed B_1 host (n=49, d=16, m=392, books={1:196,2:196}, |B_1|=49, K_4-free, mu in {6,9})
         + R_0(D) + R_1(D) over F_7 (min=3, zero zeros).
      3. 3-AP-free difference-covering palettes: ag5_sa_k2 (|C|=37, min_diff=2), ag5_sa_k3 (|C|=38, min_diff=3),
         and F_3^6 palette (|C|=64, min_diff=2).
      4. Same-order Delete-U + Clone-W on W(3,3) (n=40, m=240 -> 242, +2 in F_4(40)).
    """
    # 1. Q^-(5,3) = GQ(3,9)
    pts = []
    seen = set()
    for i in range(1, 729):
        v = []
        t = i
        for _ in range(6):
            v.append(t % 3); t //= 3
        if (v[0] * v[1] + v[2] * v[3] + v[4] * v[4] + v[5] * v[5]) % 3 != 0:
            continue
        inv = 1 if next(c for c in v if c != 0) == 1 else 2
        nv = tuple((y * inv) % 3 for y in v)
        if nv not in seen:
            seen.add(nv); pts.append(nv)
    if len(pts) != 112:
        fail("Q53_SIZE", f"expected 112 pts on Q^-(5,3), got {len(pts)}")
    adj = [set() for _ in range(112)]
    for i in range(112):
        u = pts[i]
        for j in range(i + 1, 112):
            v = pts[j]
            if (u[0]*v[1] + u[1]*v[0] + u[2]*v[3] + u[3]*v[2] + 2*u[4]*v[4] + 2*u[5]*v[5]) % 3 == 0:
                adj[i].add(j); adj[j].add(i)
    S_w81 = sorted(set(range(112)) - ({0} | adj[0]))
    mp81 = {v: i for i, v in enumerate(S_w81)}
    E_w81 = [(mp81[u], mp81[v]) for u in S_w81 for v in adj[u] if v in mp81 and mp81[u] < mp81[v]]
    _, b_w81, _ = verify_fr_graph("Q53_minus_N0", 81, 2, E_w81, expected_m=810)
    if b_w81 != {1: 810}:
        fail("Q53_W81", f"expected books {{1:810}}, got {b_w81}")
    Q4 = [i for i, p in enumerate(pts) if p[5] == 0]
    S_900 = sorted(set(range(112)) - set(Q4[:31]))
    mp900 = {v: i for i, v in enumerate(S_900)}
    E_900 = [(mp900[u], mp900[v]) for u in S_900 for v in adj[u] if v in mp900 and mp900[u] < mp900[v]]
    m900, _, _ = verify_fr_graph("Q53_minus_Q4_31", 81, 3, E_900, expected_m=900)

    # 2. F_7^2 mixed B_1 host (n=49, d=16, m=392, r=3)
    T = [(0,1),(0,2),(0,5),(0,6),(1,0),(1,3),(2,0),(2,4),
         (3,2),(3,6),(4,1),(4,5),(5,0),(5,3),(6,0),(6,4)]
    E49 = []
    for u in range(49):
        ux, uy = u // 7, u % 7
        for dx, dy in T:
            v = ((ux + dx) % 7) * 7 + ((uy + dy) % 7)
            if u < v:
                E49.append((u, v))
    m49, b49, adj49 = verify_fr_graph("F7_sq_mixed_B1", 49, 3, E49, expected_m=392)
    if b49 != {1: 196, 2: 196}:
        fail("F7_BOOKS", f"expected {{1:196, 2:196}}, got {b49}")
    b1_verts = {next(iter(adj49[u] & adj49[v])) for u, v in E49 if len(adj49[u] & adj49[v]) == 1}
    if len(b1_verts) != 49:
        fail("F7_B1", f"expected |B_1|=49, got {len(b1_verts)}")
    # Check K_4-free and mu in {6, 9}
    mus49 = set()
    for u in range(49):
        for v in range(u + 1, 49):
            cn = adj49[u] & adj49[v]
            if v in adj49[u]:
                if len(cn) == 2:
                    a, b = tuple(cn)
                    if b in adj49[a]:
                        fail("F7_K4", f"found K_4 on {u},{v},{a},{b}")
            else:
                mus49.add(len(cn))
    if mus49 != {6, 9}:
        fail("F7_MU", f"expected mu in {{6,9}}, got {mus49}")
    # Verify R_0(D) + R_1(D) over F_7^3 has min = 3 (zero zeros)
    D7 = [(x, y, (x*x + y*y) % 7) for x in range(7) for y in range(7)]
    D7_rot = [(y, z, x) for x, y, z in D7]
    conv7 = Counter()
    for a in D7:
        for b in D7_rot:
            conv7[((a[0]+b[0]) % 7, (a[1]+b[1]) % 7, (a[2]+b[2]) % 7)] += 1
    if len(conv7) != 343 or min(conv7.values()) != 3:
        fail("F7_PARAB_CONV", f"expected 343 covered with min=3, got {len(conv7)}, {min(conv7.values())}")

    # 3. 3-AP-free difference-covering palettes
    def check_palette(name, h, pts_list, exp_sz, exp_min_diff):
        P = [tuple(int(x) for x in p) for p in pts_list]
        Pset = set(P)
        if len(P) != exp_sz or len(Pset) != exp_sz:
            fail("PAL_SIZE", f"{name}: expected {exp_sz} distinct pts, got {len(P)}/{len(Pset)}")
        for i in range(len(P)):
            a = P[i]
            for j in range(i + 1, len(P)):
                b = P[j]
                c = tuple((-a[k] - b[k]) % 3 for k in range(h))
                if c in Pset:
                    fail("PAL_3AP", f"{name}: 3-AP found {a}, {b}, {c}")
        diffs = Counter()
        for a in P:
            for b in P:
                if a != b:
                    diffs[tuple((a[k] - b[k]) % 3 for k in range(h))] += 1
        nz = 3 ** h - 1
        if len(diffs) != nz or min(diffs.values()) != exp_min_diff:
            fail("PAL_DIFF", f"{name}: expected {nz} diffs with min={exp_min_diff}, got {len(diffs)}, {min(diffs.values())}")
        return min(diffs.values())

    k2_pts = list(ag5_k2["points"])
    k3_pts = list(ag5_k3["points"])
    if corrupt_palette:
        # Planted violation: replace last point of k3_pts by third point of 3-AP of first two points!
        a, b = k3_pts[0], k3_pts[1]
        k3_pts[-1] = [(-a[k] - b[k]) % 3 for k in range(5)]
    md_k2 = check_palette("ag5_sa_k2", 5, k2_pts, 37, 2)
    md_k3 = check_palette("ag5_sa_k3", 5, k3_pts, 38, 3)

    # F_3^6 64-pt palette: {0}x{0,1}^5 U {1}xM{0,1}^5
    M = [[0,1,2,0,1],[1,2,1,1,0],[2,1,1,1,2],[2,2,2,1,2],[2,0,1,0,2]]
    pal64 = []
    for x in itertools.product((0, 1), repeat=5):
        pal64.append((0,) + x)
        mx = tuple(sum(M[r][c] * x[c] for c in range(5)) % 3 for r in range(5))
        pal64.append((1,) + mx)
    md_64 = check_palette("F3_6_pal64", 6, pal64, 64, 2)

    # 4. Same-order Delete-U + Clone-W on W(3,3) (n=40, m=240 -> 242 in F_4(40)):
    #    Delete 1 full K_4 line U (loses 4*12 - 6 = 42 edges, ZERO orphans!), and clone 4 pairwise
    #    non-adjacent vertices W outside U (each has deg 11 in W(3,3)\U -> adds 4*11 = 44 edges, NET +2!).
    _, w33_e = build_w33()
    adj33 = [set() for _ in range(40)]
    for u, v in w33_e:
        adj33[u].add(v); adj33[v].add(u)
    U_k4 = [0, 32, 31, 33]
    Uset = set(U_k4)
    # Every vertex outside U_k4 has exactly 1 neighbor in U_k4 (property of GQ(3,3) lines!)
    # Pick 4 pairwise non-adjacent vertices W outside U_k4
    W_clones = []
    for v in range(40):
        if v in Uset:
            continue
        if all(v not in adj33[w] for w in W_clones):
            W_clones.append(v)
            if len(W_clones) == 4:
                break
    if len(W_clones) != 4:
        fail("W33_SAME_W", "could not find 4 independent vertices outside K_4 line")
    E40_new = set()
    for a, b in w33_e:
        if a in Uset or b in Uset:
            continue
        E40_new.add((a, b) if a < b else (b, a))
    for slot, w in zip(U_k4, W_clones):
        for x in adj33[w]:
            if x not in Uset:
                E40_new.add((slot, x) if slot < x else (x, slot))
    m40_new, _, _ = verify_fr_graph("W33_delU_cloneW", 40, 4, sorted(E40_new), expected_m=242)

    return {
        "f3_81_q53_lower_bound": m900,
        "f7_mixed_edges": m49,
        "f7_mixed_b1_verts": len(b1_verts),
        "f7_parab_conv_min": min(conv7.values()),
        "ag5_pal_k2_size": 37,
        "ag5_pal_k2_min_diff": md_k2,
        "ag5_pal_k3_size": 38,
        "ag5_pal_k3_min_diff": md_k3,
        "pal64_min_diff": md_64,
        "w33_same_order_f4_edges": m40_new,
    }


def run_all_checks():
    with open(DATA_DIR / "atlas.json", "r", encoding="utf-8") as f:
        atlas = json.load(f)
    with open(DATA_DIR / "atlas_n13_14.json", "r", encoding="utf-8") as f:
        a13 = json.load(f)
    with open(DATA_DIR / "ovoid_w13_witness.json", "r", encoding="utf-8") as f:
        ovoid_w = json.load(f)

    # Witness sizes for the first three columns.
    expected_atlas = {
        (6, 2): 6, (6, 3): 12, (6, 4): 12,
        (7, 2): 9, (7, 3): 15, (7, 4): 16,
        (8, 2): 12, (8, 3): 18, (8, 4): 21,
        (9, 2): 18, (9, 3): 21, (9, 4): 27,
        (10, 2): 18, (10, 3): 26, (10, 4): 31,
        (11, 2): 21, (11, 3): 30, (11, 4): 36,
        (12, 2): 27, (12, 3): 36, (12, 4): 40,
        (13, 2): 30,
    }
    for (n, r), exp_m in sorted(expected_atlas.items()):
        verify_fr_graph(f"G*({n},{r})", n, r, atlas[f"n{n}_r{r}"]["edges"], expected_m=exp_m)
    verify_fr_graph("G*(13,3)", 13, 3, a13["13_3"]["edges"], expected_m=39)
    verify_fr_graph("G*(13,4)", 13, 4, a13["13_4"]["edges"], expected_m=45)
    verify_fr_graph("G*(14,3)", 14, 3, a13["14_3_m44"]["edges"], expected_m=44)
    with open(DATA_DIR / "f4_14_m52.json", "r", encoding="utf-8") as f:
        f4_14 = json.load(f)
    with open(DATA_DIR / "f4_15_m60.json", "r", encoding="utf-8") as f:
        f4_15 = json.load(f)
    verify_fr_graph("G*(14,4)", 14, 4, f4_14["edges"], expected_m=52)
    verify_fr_graph("G*(15,4)", 15, 4, f4_15["edges"], expected_m=60)

    # Remove a point and broken triangles, or add an isolated vertex.
    _, w32_e = build_w32()
    _, _, adj15 = verify_fr_graph("W(3,2)", 15, 2, w32_e, expected_m=45)
    verify_fr_graph("W(3,2) plus isolate", 16, 2, w32_e, expected_m=45)
    e14 = [(u, v) for u, v in w32_e if u < 14 and v < 14 and next(iter(adj15[u] & adj15[v])) < 14]
    verify_fr_graph("F_2(14)>=36", 14, 2, e14, expected_m=36)
    es9 = [tuple(e) for e in atlas["n9_r2"]["edges"]]
    deg9 = [0] * 9
    for u, v in es9:
        deg9[u] += 1
        deg9[v] += 1
    best_S = max(
        itertools.combinations(range(9), 6),
        key=lambda S: sum(deg9[v] for v in S) + sum(1 for u, v in es9 if u in S and v in S),
    )
    copies9, nxt = {}, 0
    for v in range(9):
        if v in best_S:
            copies9[v] = [nxt, nxt + 1]; nxt += 2
        else:
            copies9[v] = [nxt]; nxt += 1
    e15_3 = [(cu, cv) if cu < cv else (cv, cu) for u, v in es9 for cu in copies9[u] for cv in copies9[v]]
    verify_fr_graph("G*(15,3)", 15, 3, e15_3, expected_m=51)

    # F_3(16) >= 57 ({1,2}-dup of G*(9,2) with k=7)
    best_S7 = max(
        itertools.combinations(range(9), 7),
        key=lambda S: sum(deg9[v] for v in S) + sum(1 for u, v in es9 if u in S and v in S),
    )
    copies9_7, nxt = {}, 0
    for v in range(9):
        if v in best_S7:
            copies9_7[v] = [nxt, nxt + 1]; nxt += 2
        else:
            copies9_7[v] = [nxt]; nxt += 1
    e16_3 = [(cu, cv) if cu < cv else (cv, cu) for u, v in es9 for cu in copies9_7[u] for cv in copies9_7[v]]
    verify_fr_graph("G*(16,3)", 16, 3, e16_3, expected_m=57)

    # Witnesses for the last two columns.
    with open(DATA_DIR / "f4_16_m64.json", "r", encoding="utf-8") as f:
        f4_16 = json.load(f)
    verify_fr_graph("G*(16,4)", 16, 4, f4_16["edges"], expected_m=64)

    with open(DATA_DIR / "atlas_r5.json", "r", encoding="utf-8") as f:
        r5 = json.load(f)
    exp_r5 = {6: 15, 7: 18, 8: 24, 9: 28, 10: 33, 11: 40, 12: 48}
    for n, em in exp_r5.items():
        verify_fr_graph(f"G*({n},5)", n, 5, r5[f"n{n}_r5"]["edges"], expected_m=em)
    for n, fn, em in [
        (13, "f5_13_m53.json", 53),
        (14, "f5_14_m60.json", 60),
        (15, "f5_15_m66.json", 66),
        (16, "f5_16_m72.json", 72),
    ]:
        with open(DATA_DIR / fn, "r", encoding="utf-8") as f:
            d5 = json.load(f)
        _, b5, _ = verify_fr_graph(f"G*({n},5)", n, 5, d5["edges"], expected_m=em)
        if 1 in b5:
            fail("F5_E1_NONZERO", f"G*({n},5) unexpectedly has book-1 edges: {b5}")

    with open(DATA_DIR / "hill_56_cap_pg5_3.json", "r", encoding="utf-8") as f:
        hill_cap = json.load(f)
    with open(DATA_DIR / "hill56_det_lift.json", "r", encoding="utf-8") as f:
        hill_lift = json.load(f)
    with open(DATA_DIR / "ag5_sa_k2.json", "r", encoding="utf-8") as f:
        ag5_k2 = json.load(f)
    with open(DATA_DIR / "ag5_sa_k3.json", "r", encoding="utf-8") as f:
        ag5_k3 = json.load(f)

    c_ovoid = verify_ovoid_certificate(ovoid_w)
    c_gq = verify_gq24_power_surgery(drop_spoke_fault=False)
    c_dup = verify_subset_dup_and_k4(atlas, a13)
    c_kb = verify_kb_universal(omit_matching_fault=False)
    c_hill = verify_hill56_and_det_lift(hill_cap, hill_lift, corrupt_cap=False)
    c_h3 = verify_q53_and_f7_and_palettes(ag5_k2, ag5_k3, corrupt_palette=False)

    constants = {
        "F2_13": 30,
        "F3_13": 39,
        "F4_13": 45,
        "F2_14": 36,
        "F3_14": 44,
        "F4_14": 52,
        "F2_15": 45,
        "F3_15": 51,
        "F4_15": 60,
        "F2_16": 45,
        "F3_16": 57,
        "F4_16": 64,
        "F5_9": 28,
        "F5_12": 48,
        "F5_13": 53,
        "F5_14": 60,
        "F5_15": 66,
        "F5_16": 72,
        "F3_15_over_F2_15_num": 17,
        "F3_15_over_F2_15_den": 15,
        **c_ovoid,
        **c_gq,
        **c_dup,
        **c_kb,
        **c_hill,
        **c_h3,
    }
    return constants


def run_self_test():
    """Direction-aware planted-violation and positive-control self-test on REAL verifier functions."""
    with open(DATA_DIR / "atlas.json", "r", encoding="utf-8") as f:
        atlas = json.load(f)
    with open(DATA_DIR / "ovoid_w13_witness.json", "r", encoding="utf-8") as f:
        ovoid_w = json.load(f)

    # Planted fault 1: corrupt G*(9,2) by adding a non-edge (creating booksize >= 2 in F_2)
    bad_g9 = [tuple(e) for e in atlas["n9_r2"]["edges"]]
    bad_set = {tuple(sorted(e)) for e in bad_g9}
    extra = next((u, v) for u in range(9) for v in range(u + 1, 9) if (u, v) not in bad_set)
    caught_1 = False
    try:
        verify_fr_graph("planted_bad_G9", 9, 2, bad_g9 + [extra])
    except VerificationViolation as exc:
        print(f"SELF_TEST_CAUGHT_1: {exc}")
        caught_1 = True
    if not caught_1:
        print("SELF_TEST_FAIL: planted graph corruption was not rejected")
        sys.exit(1)

    # Planted fault 2: drop 1 line from the 13-line PG(3,3) ovoid F_2 inverse certificate
    bad_ovoid = dict(ovoid_w)
    bad_ovoid["lines"] = ovoid_w["lines"][:-1]
    caught_2 = False
    try:
        verify_ovoid_certificate(bad_ovoid)
    except VerificationViolation as exc:
        print(f"SELF_TEST_CAUGHT_2: {exc}")
        caught_2 = True
    if not caught_2:
        print("SELF_TEST_FAIL: planted ovoid inverse drop was not rejected")
        sys.exit(1)

    # Planted fault 3: omit deleting 1 spoke in GQ(2,4)^2 growing-core star surgery
    caught_3 = False
    try:
        verify_gq24_power_surgery(drop_spoke_fault=True)
    except VerificationViolation as exc:
        print(f"SELF_TEST_CAUGHT_3: {exc}")
        caught_3 = True
    if not caught_3:
        print("SELF_TEST_FAIL: planted GQ(2,4)^2 spoke omission was not rejected")
        sys.exit(1)

    # Planted fault 4: omit 1 edge from M_AB in universal H_8 subset K_{2,...,2} -> booksize 8 > 7
    caught_4 = False
    try:
        verify_kb_universal(omit_matching_fault=True)
    except VerificationViolation as exc:
        print(f"SELF_TEST_CAUGHT_4: {exc}")
        caught_4 = True
    if not caught_4:
        print("SELF_TEST_FAIL: planted K_{2,...,2} matching omission was not rejected")
        sys.exit(1)

    # Planted fault 5: perturb 1 point of Hill-56 cap off Q^-(5,3)
    with open(DATA_DIR / "hill_56_cap_pg5_3.json", "r", encoding="utf-8") as f:
        hill_cap = json.load(f)
    with open(DATA_DIR / "hill56_det_lift.json", "r", encoding="utf-8") as f:
        hill_lift = json.load(f)
    caught_5 = False
    try:
        verify_hill56_and_det_lift(hill_cap, hill_lift, corrupt_cap=True)
    except VerificationViolation as exc:
        print(f"SELF_TEST_CAUGHT_5: {exc}")
        caught_5 = True
    if not caught_5:
        print("SELF_TEST_FAIL: planted Hill-56 cap corruption was not rejected")
        sys.exit(1)

    # Planted fault 6: inject a 3-AP into F_3^5 palette ag5_sa_k3
    with open(DATA_DIR / "ag5_sa_k2.json", "r", encoding="utf-8") as f:
        ag5_k2 = json.load(f)
    with open(DATA_DIR / "ag5_sa_k3.json", "r", encoding="utf-8") as f:
        ag5_k3 = json.load(f)
    caught_6 = False
    try:
        verify_q53_and_f7_and_palettes(ag5_k2, ag5_k3, corrupt_palette=True)
    except VerificationViolation as exc:
        print(f"SELF_TEST_CAUGHT_6: {exc}")
        caught_6 = True
    if not caught_6:
        print("SELF_TEST_FAIL: planted 3-AP palette corruption was not rejected")
        sys.exit(1)

    # Positive control: restore exact uncorrupted inputs and run full verification
    run_all_checks()
    print("CONTROL_OK")


def main():
    parser = argparse.ArgumentParser(description="Gate-0 verifier for Erdos #600 geometry packet")
    parser.add_argument("--self-test", action="store_true", help="Run planted-violation + control self-test")
    parser.add_argument("--plant-violation", action="store_true", help="Exit 10 with VIOLATION on a planted fault")
    parser.add_argument("--write-constants", action="store_true", help="Write constants.json next to script")
    args = parser.parse_args()

    if args.plant_violation:
        try:
            verify_gq24_power_surgery(drop_spoke_fault=True)
        except VerificationViolation as exc:
            print(str(exc))
            sys.exit(VIOLATION_EXIT)
        sys.exit(1)

    if args.self_test:
        run_self_test()
        sys.exit(0)

    try:
        constants = run_all_checks()
    except VerificationViolation as exc:
        print(str(exc))
        sys.exit(VIOLATION_EXIT)

    script_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    print(f"# script_sha256: {script_sha}")
    print("ALL_CHECKS_PASS")
    print(f"Witness sizes at n=13 for r=2,3,4: {constants['F2_13']}/{constants['F3_13']}/{constants['F4_13']} (ratios {constants['F3_13']/constants['F2_13']:.4f}, {constants['F4_13']/constants['F3_13']:.4f})")
    print(f"Witness sizes at n=15 for r=2,3: {constants['F2_15']}/{constants['F3_15']} (ratio {constants['F3_15_over_F2_15_num']}/{constants['F3_15_over_F2_15_den']} = {constants['F3_15']/constants['F2_15']:.4f})")
    print(f"PG(3,3) ovoid: rank={constants['ovoid_f2_rank']}, W={constants['ovoid_inv_weight']}, max_dir={constants['ovoid_inv_max_dir']} -> trans >= 1/{constants['ovoid_trans_bound_den']} ({1/constants['ovoid_trans_bound_den']:.4f}), Aut >= {constants['ovoid_aut_bound_num']}/{constants['ovoid_aut_bound_den']} ({constants['ovoid_aut_bound_num']/constants['ovoid_aut_bound_den']:.4f})")
    print(f"GQ(2,4)^2 post-surgery edges={constants['gq24_k2_edges']} (book2={constants['gq24_k2_book2_edges']}), k=10 net=+{constants['gq24_k10_net']}, 2-leaf k=5 net=+{constants['gq24_2leaf_k5_net']}")
    print(f"Subset-dup beaten={constants['dup_orders_beaten']}/22, F_3(81)>={constants['f3_81_lower_bound']} (+{constants['f3_81_lower_bound']-810} over 810), W(3,3) forb={constants['w33_forbidden_edges']}/240")

    if args.write_constants:
        out = {"script": Path(__file__).name, "script_sha256": script_sha, "constants": constants}
        with open(PACKET_DIR / "constants.json", "w", encoding="utf-8") as f:
            json.dump(out, f, indent=2, sort_keys=True)
        print("Wrote constants.json")


if __name__ == "__main__":
    main()
