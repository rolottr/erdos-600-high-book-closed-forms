#!/usr/bin/env python3
"""Deterministic Gate-0 verifier for the Erdős #600 SAT atlas.

Uses pure Python standard library and exact integer/Fraction arithmetic.
Re-verifies:
  1. All 33 SAT witnesses (r=2 n=3..15, r=3 n=3..12, r=4 n=3..12).
  2. Exact algebraic Matching-Lemma obstruction graphs: KG(6,2)=GQ(2,2), GQ(2,4),
     W(3)=GQ(3,3), paraboloid RS graph G_3, and diameter-2 SRG(81,20,1,6)=G_3+K_3.
  3. Exact KG(6,2) k_del=3 (+3 gain) local replacement witness.
  4. Explicit K_{k,k,k} (k=2,3,4) subgraph-deletion witnesses (6/12, 21/27, 40/48).
  5. subcubic 3-free IS discharging proof and coeff-1 bound on
     12 canonical tight and adversarial subcubic graphs.
"""

from collections import Counter
from fractions import Fraction
import hashlib
import itertools
import json
from pathlib import Path
import sys

VIOLATION_EXIT = 10
PACKET_DIR = Path(__file__).resolve().parent
WITNESS_DIR = PACKET_DIR / "witnesses"


class VerificationViolation(Exception):
    """Raised on any failed exact mathematical verification condition."""


def popcount(x):
    return bin(x).count("1")


def check_triangle_bounds(n, edges, r, expected_m=None, expected_min_ne_pos=None, label="graph"):
    """Exact integer verification that every edge lies in [1, r-1] triangles.

    Returns (m, edge_t_hist, nonedge_c_hist).
    """
    adj = [0] * n
    seen = set()
    for u, v in edges:
        if u == v or not (0 <= u < n and 0 <= v < n):
            raise VerificationViolation(f"{label}: invalid edge ({u},{v}) for n={n}")
        a, b = (u, v) if u < v else (v, u)
        if (a, b) in seen:
            raise VerificationViolation(f"{label}: duplicate edge ({a},{b})")
        seen.add((a, b))
        adj[a] |= 1 << b
        adj[b] |= 1 << a

    m = len(seen)
    if expected_m is not None and m != expected_m:
        raise VerificationViolation(f"{label}: edge count {m} != expected {expected_m}")

    edge_t = Counter()
    nonedge_c = Counter()
    for u in range(n):
        au = adj[u]
        for v in range(u + 1, n):
            cn = popcount(au & adj[v])
            if (au >> v) & 1:
                if cn < 1 or cn > r - 1:
                    raise VerificationViolation(
                        f"{label}: edge ({u},{v}) lies in {cn} triangles, outside [1, {r - 1}]"
                    )
                edge_t[cn] += 1
            else:
                nonedge_c[cn] += 1

    if expected_min_ne_pos is not None:
        pos_ne = [c for c in nonedge_c if c > 0]
        min_pos = min(pos_ne) if pos_ne else 0
        if min_pos < expected_min_ne_pos:
            raise VerificationViolation(
                f"{label}: min positive non-edge codegree {min_pos} < {expected_min_ne_pos}"
            )
    return m, dict(sorted(edge_t.items())), dict(sorted(nonedge_c.items()))


def build_kg62():
    pairs = [(i, j) for i in range(6) for j in range(i + 1, 6)]
    edges = []
    for a in range(len(pairs)):
        for b in range(a + 1, len(pairs)):
            if set(pairs[a]).isdisjoint(pairs[b]):
                edges.append((a, b))
    return 15, edges


def build_gq24():
    verts = (
        [("a", i) for i in range(6)]
        + [("b", i) for i in range(6)]
        + [("c", (i, j)) for i in range(6) for j in range(i + 1, 6)]
    )
    edges = []
    for i in range(27):
        tu, vu = verts[i]
        for j in range(i + 1, 27):
            tv, vv = verts[j]
            hit = False
            if (tu == "a" and tv == "b") or (tu == "b" and tv == "a"):
                hit = vu != vv
            elif tu in ("a", "b") and tv == "c":
                hit = vu in vv
            elif tv in ("a", "b") and tu == "c":
                hit = vv in vu
            elif tu == "c" and tv == "c":
                hit = set(vu).isdisjoint(vv)
            if hit:
                edges.append((i, j))
    return 27, edges


def build_w3():
    pts = []
    seen = set()
    for v in itertools.product(range(3), repeat=4):
        if not any(v):
            continue
        neg = tuple((-x) % 3 for x in v)
        if v not in seen and neg not in seen:
            pts.append(v)
            seen.add(v)
    edges = []
    for i in range(len(pts)):
        u = pts[i]
        for j in range(i + 1, len(pts)):
            v = pts[j]
            if (u[0] * v[1] - u[1] * v[0] + u[2] * v[3] - u[3] * v[2]) % 3 == 0:
                edges.append((i, j))
    return len(pts), edges


def build_paraboloid_g3(plant_k3=False):
    p = 3
    # alpha = 2 is non-square mod 3 => x^2 - 2*y^2 = x^2 + y^2 mod 3
    s_set = [(x, y, (x * x + y * y) % p) for x in range(p) for y in range(p)]

    def vid(part, x, y, z):
        return part * 27 + (x * p + y) * p + z

    edge_set = set()
    for x in range(p):
        for y in range(p):
            for z in range(p):
                a = vid(0, x, y, z)
                b0 = vid(1, x, y, z)
                for sx, sy, sz in s_set:
                    b = vid(1, (x + sx) % p, (y + sy) % p, (z + sz) % p)
                    c1 = vid(2, (x + sx) % p, (y + sy) % p, (z + sz) % p)
                    c2 = vid(2, (x + 2 * sx) % p, (y + 2 * sy) % p, (z + 2 * sz) % p)
                    for u, v in ((a, b), (b0, c1), (a, c2)):
                        edge_set.add((u, v) if u < v else (v, u))
    if plant_k3:
        for part in range(3):
            for x in range(p):
                for y in range(p):
                    for z1 in range(p):
                        for z2 in range(z1 + 1, p):
                            u, v = vid(part, x, y, z1), vid(part, x, y, z2)
                            edge_set.add((u, v) if u < v else (v, u))
    return 81, sorted(edge_set)


def verify_kkkk_deletion(k, drop_extra_edge=False):
    """Verify exact (1, k-1)-triangle subgraph of K_{k,k,k} obtained by deleting
    3 perfect matchings for k=2 (leaving 6/12 edges) or 2 perfect matchings for k>=3
    (leaving 3*k^2 - 2*k edges)."""
    n = 3 * k
    edges = []
    for i in range(k):
        for j in range(k):
            # A x B: delete matching i == j
            if i != j:
                edges.append((i, k + j))
            # B x C: delete matching i == j
            if i != j:
                edges.append((k + i, 2 * k + j))
            # A x C: for k == 2 delete matching i != j (leaving i == j so 2 disjoint K_3);
            # for k >= 3 keep ALL of A x C!
            if k == 2:
                if i == j:
                    edges.append((i, 2 * k + j))
            else:
                edges.append((i, 2 * k + j))
    if drop_extra_edge:
        # Planted violation: add back a deleted matching edge (0, k+0) so it hits k triangles
        edges.append((0, k))
    expected_m = None if drop_extra_edge else (6 if k == 2 else (3 * k * k - 2 * k))
    m, et, _ = check_triangle_bounds(
        n, edges, r=k, expected_m=expected_m, label=f"K_{k},{k},{k}_sub"
    )
    return 3 * k * k, m, et


def verify_subcubic_discharging(name, n, edges, budget_per_selected=12):
    """Exact branch-and-bound optimal 3-free IS (max |I|, then min sum deg) and
    verification of discharging rule + coeff-1 inequality."""
    adj = [0] * n
    for u, v in edges:
        adj[u] |= 1 << v
        adj[v] |= 1 << u
    deg = [popcount(adj[u]) for u in range(n)]
    if any(d > 3 for d in deg):
        raise VerificationViolation(f"{name}: vertex degree exceeds 3")
    deg3 = [u for u in range(n) if deg[u] == 3]

    best = [0, 10**9, 0]  # [sz, dsum, mask]

    def dfs(mask, sz, dsum, avail):
        if sz + popcount(avail) < best[0]:
            return
        for v in deg3:
            if not ((mask >> v) & 1) and (adj[v] & mask) == adj[v]:
                return
        if not avail:
            if sz > best[0] or (sz == best[0] and dsum < best[1]):
                best[0], best[1], best[2] = sz, dsum, mask
            return
        lsb = avail & -avail
        u = lsb.bit_length() - 1
        rest = avail ^ lsb
        dfs(mask | lsb, sz + 1, dsum + deg[u], rest & ~adj[u])
        dfs(mask, sz, dsum, rest)

    dfs(0, 0, 0, (1 << n) - 1)
    sz, _, mask = best
    sel = {u for u in range(n) if (mask >> u) & 1}

    # Verify discharging rule:
    charge = [0] * n
    for u in sel:
        d = deg[u]
        paid = (6 - d) * (1 + d)
        if paid > budget_per_selected:
            raise VerificationViolation(
                f"{name}: selected vertex {u} (deg={d}) paid {paid} > budget {budget_per_selected}"
            )
        charge[u] += 6 - d
        for v in range(n):
            if (adj[u] >> v) & 1:
                charge[v] += 6 - d

    a0, a2 = 0, 0
    for w in range(n):
        if w in sel:
            continue
        nbrs_sel = popcount(adj[w] & mask)
        if nbrs_sel >= 3:
            raise VerificationViolation(f"{name}: outside vertex {w} has {nbrs_sel} neighbors in I")
        if nbrs_sel == 0:
            a0 += 1
        elif nbrs_sel == 2:
            a2 += 1
            if deg[w] == 3:
                out_mask = adj[w] & ~mask
                out_v = out_mask.bit_length() - 1
                fwd = charge[w] - 3
                if fwd < 3:
                    raise VerificationViolation(f"{name}: blocker {w} forward {fwd} < 3")
                charge[w] -= fwd
                charge[out_v] += fwd

    for v in range(n):
        need = 6 - deg[v]
        if charge[v] < need:
            raise VerificationViolation(
                f"{name}: vertex {v} (deg={deg[v]}) got charge {charge[v]} < need {need}"
            )

    m_val = 3 * n - len(edges)
    if m_val > 6 * sz - (a2 - a0):
        raise VerificationViolation(
            f"{name}: coeff-1 bound failed: m={m_val} > 6*{sz} - ({a2}-{a0})"
        )
    return sz, m_val, a2 - a0


def build_canonical_subcubic_suite():
    suite = []
    # K3, K4
    suite.append(("K3", 3, [(0, 1), (1, 2), (0, 2)]))
    suite.append(("K4", 4, [(i, j) for i in range(4) for j in range(i + 1, 4)]))
    # Q3 cube
    q3_edges = []
    for x in range(8):
        for b in (1, 2, 4):
            y = x ^ b
            if x < y:
                q3_edges.append((x, y))
    suite.append(("Q3_cube", 8, q3_edges))
    # K_{3,3}
    suite.append(("K33", 6, [(i, 3 + j) for i in range(3) for j in range(3)]))
    # Petersen (10)
    pet = [(i, (i + 1) % 5) for i in range(5)] + [
        (5 + i, 5 + (i + 2) % 5) for i in range(5)
    ] + [(i, 5 + i) for i in range(5)]
    suite.append(("Petersen", 10, pet))
    # Heawood (14): incidence of PG(2,2) / cyclic LCF [5,-5]^7
    hea = [(i, (i + 1) % 14) for i in range(14)] + [
        (i, (i + 5) % 14) for i in range(0, 14, 2)
    ]
    suite.append(("Heawood_14", 14, sorted({(min(u, v), max(u, v)) for u, v in hea})))
    # Prisms 5, 6
    for k in (5, 6):
        pe = (
            [(i, (i + 1) % k) for i in range(k)]
            + [(k + i, k + (i + 1) % k) for i in range(k)]
            + [(i, k + i) for i in range(k)]
        )
        suite.append((f"Prism_{k}", 2 * k, sorted({(min(u, v), max(u, v)) for u, v in pe})))
    # DiamondCycles 2, 3
    for k in (2, 3):
        de = []
        for i in range(k):
            b = 4 * i
            de.extend([(b, b + 1), (b, b + 2), (b + 1, b + 2), (b + 1, b + 3), (b + 2, b + 3)])
            de.append((4 * i + 3, 4 * ((i + 1) % k)))
        suite.append((f"DiamondCycle_{k}", 4 * k, sorted({(min(u, v), max(u, v)) for u, v in de})))
    # TriCycles 2, 3
    for k in (2, 3):
        te = []
        for i in range(k):
            b = 3 * i
            te.extend([(b, b + 1), (b + 1, b + 2), (b, b + 2)])
            te.append((3 * i + 2, 3 * ((i + 1) % k)))
        suite.append((f"TriCycle_{k}", 3 * k, sorted({(min(u, v), max(u, v)) for u, v in te})))
    return suite


def run_all_checks(emit_constants=False):
    constants = {}

    # 1. Re-verify all 33 SAT witnesses
    expected_tables = {
        2: {3: 3, 4: 3, 5: 6, 6: 6, 7: 9, 8: 12, 9: 18, 10: 18, 11: 21, 12: 27, 13: 30, 14: 36, 15: 45},
        3: {3: 3, 4: 6, 5: 8, 6: 12, 7: 15, 8: 18, 9: 21, 10: 26, 11: 30, 12: 36},
        4: {3: 3, 4: 6, 5: 10, 6: 12, 7: 16, 8: 21, 9: 27, 10: 31, 11: 36, 12: 40},
    }
    witness_count = 0
    zero_eligible_witnesses = []
    for r, table in expected_tables.items():
        for n, exp_f in table.items():
            wpath = WITNESS_DIR / f"ext_r{r}_n{n}.json"
            if not wpath.exists():
                raise VerificationViolation(f"Missing witness file: {wpath.name}")
            data = json.loads(wpath.read_text())
            if data["n"] != n or data["r"] != r or data["f"] != exp_f:
                raise VerificationViolation(f"Witness metadata mismatch in {wpath.name}")
            edges = [tuple(e) for e in data["edges"]]
            m, et, nc = check_triangle_bounds(n, edges, r, expected_m=exp_f, label=f"ext_r{r}_n{n}")
            elig = sum(cnt for c, cnt in nc.items() if 1 <= c <= r)
            if elig == 0 and n >= 6:
                zero_eligible_witnesses.append(f"r{r}_n{n}")
            witness_count += 1

    print(f"[1] Verified {witness_count} SAT witnesses (r=2 n=3..15, r=3..4 n=3..12).")
    print(f"    Zero-eligible-pair witnesses (n>=6): {zero_eligible_witnesses}")

    # Exact ratio spot-checks with exact Fraction + human-readable float
    r12_32 = Fraction(expected_tables[3][12], expected_tables[2][12])
    r12_43 = Fraction(expected_tables[4][12], expected_tables[3][12])
    print(f"    n=12 witness ratios: m(12,3)/m(12,2) = {r12_32} ({float(r12_32):.6f}), m(12,4)/m(12,3) = {r12_43} ({float(r12_43):.6f})")

    # 2. Exact algebraic Matching-Lemma obstruction graphs
    n_kg, e_kg = build_kg62()
    m_kg, et_kg, nc_kg = check_triangle_bounds(n_kg, e_kg, r=2, expected_m=45, expected_min_ne_pos=3, label="KG(6,2)")
    n_gq, e_gq = build_gq24()
    m_gq, et_gq, nc_gq = check_triangle_bounds(n_gq, e_gq, r=2, expected_m=135, expected_min_ne_pos=5, label="GQ(2,4)")
    n_w3, e_w3 = build_w3()
    m_w3, et_w3, nc_w3 = check_triangle_bounds(n_w3, e_w3, r=3, expected_m=240, expected_min_ne_pos=4, label="W(3)")
    n_g3, e_g3 = build_paraboloid_g3(plant_k3=False)
    m_g3, et_g3, nc_g3 = check_triangle_bounds(n_g3, e_g3, r=2, expected_m=729, expected_min_ne_pos=4, label="G_3")
    n_s81, e_s81 = build_paraboloid_g3(plant_k3=True)
    m_s81, et_s81, nc_s81 = check_triangle_bounds(n_s81, e_s81, r=2, expected_m=810, expected_min_ne_pos=6, label="SRG(81,20,1,6)")
    if 0 in nc_s81:
        raise VerificationViolation("SRG(81,20,1,6) should be diameter-2 (zero codeg-0 non-edges)")

    print(
        f"[2] Verified algebraic obstructions: KG(6,2) m={m_kg} ne={nc_kg}; "
        f"GQ(2,4) m={m_gq} ne={nc_gq}; W(3) m={m_w3} ne={nc_w3}; "
        f"G_3 m={m_g3} ne={nc_g3}; SRG(81) m={m_s81} ne={nc_s81}."
    )

    # 3. KG(6,2) k_del=3 (+3 gain) local replacement witness
    del_set = {(0, 9), (0, 14), (9, 14)}
    add_set = {(0, 5), (0, 6), (4, 14), (8, 14), (9, 12), (9, 13)}
    kg_set = set(e_kg)
    if not del_set.issubset(kg_set) or not add_set.isdisjoint(kg_set):
        raise VerificationViolation("KG(6,2) replacement del/add sets invalid")
    rep_edges = sorted((kg_set - del_set) | add_set)
    m_rep, et_rep, _ = check_triangle_bounds(15, rep_edges, r=3, expected_m=48, label="KG(6,2)_kdel3")
    print(f"[3] Verified KG(6,2) k_del=3 replacement: m={m_rep} (+3 gain), edge_t={et_rep}.")

    # 4. Explicit K_{k,k,k} (k=2,3,4) subgraph-deletion witnesses
    k_ratios = {}
    for k in (2, 3, 4):
        orig_m, sub_m, _ = verify_kkkk_deletion(k)
        frac = Fraction(orig_m, sub_m)
        k_ratios[k] = (orig_m, sub_m, frac)
        print(
            f"[4] Verified K_{k},{k},{k} deletion: {sub_m}/{orig_m} kept, "
            f"ratio = {frac} ({float(frac):.6f}), loss = {Fraction(orig_m - sub_m, orig_m)} ({float(Fraction(orig_m - sub_m, orig_m)):.6f})."
        )

    # 5. subcubic discharging & coeff-1 bound on 12 canonical graphs
    suite = build_canonical_subcubic_suite()
    sub_checked = 0
    for name, n_s, e_s in suite:
        verify_subcubic_discharging(name, n_s, e_s, budget_per_selected=12)
        sub_checked += 1
    print(f"[5] Verified discharging & coeff-1 bound on {sub_checked} canonical subcubic graphs (0 fails).")

    script_sha = hashlib.sha256(Path(__file__).read_bytes()).hexdigest()
    constants = {
        "script": Path(__file__).name,
        "script_sha256": script_sha,
        "witness_count": witness_count,
        "f_15_2": expected_tables[2][15],
        "e_15_2": expected_tables[2][15] + 1,
        "f_12_3": expected_tables[3][12],
        "e_12_3": expected_tables[3][12] + 1,
        "f_12_4": expected_tables[4][12],
        "e_12_4": expected_tables[4][12] + 1,
        "kg62_edges": m_kg,
        "kg62_nonedge_codeg": 3,
        "kg62_kdel3_edges": m_rep,
        "gq24_edges": m_gq,
        "gq24_nonedge_codeg": 5,
        "w3_edges": m_w3,
        "w3_nonedge_codeg": 4,
        "g3_edges": m_g3,
        "srg81_edges": m_s81,
        "srg81_nonedge_codeg": 6,
        "k222_sub_edges": k_ratios[2][1],
        "k333_sub_edges": k_ratios[3][1],
        "k444_sub_edges": k_ratios[4][1],
        "canonical_subcubic_checked": sub_checked,
        "ratio_12_3_over_2": f"{r12_32.numerator}/{r12_32.denominator}",
        "ratio_12_4_over_3": f"{r12_43.numerator}/{r12_43.denominator}",
    }
    if emit_constants:
        (PACKET_DIR / "constants.json").write_text(json.dumps(constants, indent=1, sort_keys=True) + "\n")
    print("ALL_CHECKS_PASSED")
    return constants


def run_self_test():
    """Direction-aware planted-failure self-test calling real verifier functions."""
    # Planted violation 1: add a non-edge (0, 5) to KG(6,2) -> violates r=2 upper bound (1 triangle)
    n_kg, e_kg = build_kg62()
    bad_kg_edges = e_kg + [(0, 5)]
    caught_1 = False
    try:
        check_triangle_bounds(n_kg, bad_kg_edges, r=2, label="planted_KG62_plus_edge")
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_1_kg62_overflow -> {exc}")
        caught_1 = True

    # Planted violation 2: tighten discharging budget 12 -> 11 on tight Q3 cube
    q3_edges = [e for name, _, e in build_canonical_subcubic_suite() if name == "Q3_cube"][0]
    caught_2 = False
    try:
        verify_subcubic_discharging("planted_Q3_tight_budget", 8, q3_edges, budget_per_selected=11)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_2_discharging_budget -> {exc}")
        caught_2 = True

    # Planted violation 3: add back a deleted matching edge in K_{3,3,3} -> violates cap=2
    caught_3 = False
    try:
        verify_kkkk_deletion(3, drop_extra_edge=True)
    except VerificationViolation as exc:
        print(f"VIOLATION: planted_3_k333_cap_overflow -> {exc}")
        caught_3 = True

    if not (caught_1 and caught_2 and caught_3):
        print("SELF_TEST_ERROR: failed to catch all planted violations")
        return 1

    # Positive control on restored conditions
    check_triangle_bounds(n_kg, e_kg, r=2, expected_m=45, expected_min_ne_pos=3, label="control_KG62")
    verify_subcubic_discharging("control_Q3", 8, q3_edges, budget_per_selected=12)
    verify_kkkk_deletion(3, drop_extra_edge=False)
    print("CONTROL_OK")
    return 0


def main():
    if "--self-test" in sys.argv:
        # Also support single-violation exit 10 when invoked with --self-test-fail
        sys.exit(run_self_test())
    if "--self-test-fail" in sys.argv:
        n_kg, e_kg = build_kg62()
        try:
            check_triangle_bounds(n_kg, e_kg + [(0, 5)], r=2, label="planted_KG62_plus_edge")
        except VerificationViolation as exc:
            print(f"VIOLATION: {exc}")
            sys.exit(VIOLATION_EXIT)
        sys.exit(1)
    try:
        run_all_checks(emit_constants="--emit" in sys.argv)
    except VerificationViolation as exc:
        print(f"VIOLATION: {exc}")
        sys.exit(VIOLATION_EXIT)


if __name__ == "__main__":
    main()
