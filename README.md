# Erdős Problem #600 — High-book closed forms and consecutive triangle thresholds

**Both fixed-parameter limits remain open.** For each fixed $r\ge 2$, [Erdős #600](https://www.erdosproblems.com/600) asks whether, as $n\to\infty$,

$$e(n,r+1)-e(n,r)\to\infty \qquad\text{and}\qquad e(n,r+1)/e(n,r)\to 1.$$

Here $e(n,r)$ is the least edge count forcing an edge in at least $r$ triangles among simple graphs on $n$ vertices in which every edge belongs to a triangle. Write $F_r(n)=e(n,r)-1=M_{r-1}(n)$ for the largest admissible edge count when each edge lies in one through $r-1$ triangles.

**Nicolas Fernando Martini** · [nmartini.dev@gmail.com](mailto:nmartini.dev@gmail.com) · [Apache 2.0](LICENSE) · [Citation](CITATION.cff)

## What v0.2.0 adds

### Two proofs of a sharp comparison

For every $n$,

$$e(n,3)-1\le 2\bigl(e(n,2)-1\bigr).$$

Every graph with one or two triangles per edge contains a spanning subgraph with **at least half its edges** and exactly one triangle per retained edge. Apply this to a graph attaining $F_3(n)$. The factor is sharp already at $n=4$, where $K_4$ has six edges and two distinct triangles must share an edge, so $F_2(4)=3$. This finite bound leaves the limiting ratio at fixed $r=2$ unresolved.

Both proofs form a graph $H$ whose vertices are triangles and whose adjacency means sharing an edge. Its maximum degree is at most three. They choose an independent set $J$ meeting each open neighborhood at most twice, with $12|J|\ge 6|V(H)|-\sum_v d_H(v)$. If the original graph has $m$ edges and $t$ triangles, exactly $3t-m$ edges lie in two triangles. Thus the right side is $2m$. The chosen triangles contribute $3|J|$ edges. Any additional triangle in their union would need three chosen neighbors, which the selection forbids.

* [E600.lean](lean/camp5/E600.lean) proves `Erdos600.Structural.thin_independent`, `clean_triples`, `half_extract` and `half_threshold`. Its `triple_cover` formalizes the [Chvátal–McDiarmid–Tuza transversal bound](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v13i1r59/pdf/#page=3), proved independently in *Small transversals in hypergraphs* (V. Chvátal and C. McDiarmid, 1992) and *Covering all cliques of a graph* (Z. Tuza, 1990). A system of $b$ triples on $a$ points has a hitting set of size at most $(a+b)/4$. Here the triples are the crowded neighborhoods inside an independent set.
* [Half.lean](lean/consecutive_two/Half.lean) proves `TrianglePacking.subcubic` and `TrianglePacking.half_extraction` by maximizing the sum of weights $6-d_H(v)$ over valid selections and redistributing those weights. [Extraction.lean](lean/consecutive_two/Extraction.lean) applies the lemma in `Erdos600.extract_half` and proves `Erdos600.consecutive_two` in the equivalent form $e(n,3)+1\le 2e(n,2)$.

### Other formal results and scope

The 433 named results in `E600.lean` include `frequently_large_gap` (for every fixed $r\ge2$ and $k$, the gap exceeds $k$ infinitely often) and `growing_ratio` (the ratio tends to one as $r$ grows, along any sequence of graph orders). Infinitely many large gaps leave open what happens at intervening orders. The growing-parameter hypothesis leaves out fixed $r$.

[Juanfran Alcántara](https://github.com/juanfran/erdos-600-triangle-thresholds/blob/1a9a2d052be723c943827beced1f0a0dca2cb2f9/proof.md) gives stronger quantitative partial results, including long intervals of large gaps and the uniform estimate $1+O((\log r)/r)$ as $r$ grows. His [extraction examples](https://github.com/juanfran/erdos-600-triangle-thresholds/blob/1a9a2d052be723c943827beced1f0a0dca2cb2f9/extraction.md) concern losses under edge deletion. No priority claim is intended.

| Project | Lean | Named results checked |
| --- | --- | --- |
| [camp5](lean/camp5) | 4.36.0 | 433 structural results and 4 definitional checks |
| [consecutive_two](lean/consecutive_two) | 4.34.1 | 4 public results and 12 private helpers |

[UpstreamCheck.lean](lean/camp5/UpstreamCheck.lean) checks the predicate, threshold and two statement types by reflexivity against [Formal Conjectures at 9fa70ba](https://github.com/google-deepmind/formal-conjectures/blob/9fa70ba386c1ff92350ac190374a8b728fae7f38/FormalConjectures/ErdosProblems/600.lean). The four checks concern definitions and types only. The structural proofs do not import the open problem statements. The second project adapts the [triangle definition](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjecturesForMathlib/Combinatorics/SimpleGraph/Clique.lean) and [threshold definitions](https://github.com/google-deepmind/formal-conjectures/blob/d3b74b2516d5aff14ed558968a7459b6718af234/FormalConjectures/ErdosProblems/600.lean) separately.

### Gate-0 finite checks

* [SAT atlas](gate0/atlas) checks 33 graph witnesses for $r=2$ at orders 3 through 15 and $r=3,4$ at orders 3 through 12. It also checks local replacements, tripartite deletions and 12 subcubic examples.
* [Geometry and constructions](gate0/geometry) checks witnesses for 44 cells with $6\le n\le16$ and $2\le r\le5$, including the 15-vertex Kneser graph with one isolated vertex at $(16,2)$. It also checks finite geometry, palette and graph surgery examples. The averaging calculation takes the listed [A400028](https://oeis.org/A400028) values as inputs.
* [Finite tests](gate0/constructions) check tensor constructions, completion, exchanges on all 12,068 labelled six-vertex subcubic graphs and augmentation on 6,114 nonempty triangle-covered graphs of order six.

The atlas ranges overlap. Each checked graph with $m$ edges establishes $F_r(n)\ge m$. The scripts check explicit witnesses and arithmetic. They do not replay SAT unsatisfiability proofs or certify optimality of the atlas entries.

The following table gives the verified witness sizes $m$ in the 44-cell packet. Each column uses the threshold parameter $r$, so the maximum allowed number of triangles per edge is $r-1$.

| $n$ | $r=2$ | $r=3$ | $r=4$ | $r=5$ |
| ---: | ---: | ---: | ---: | ---: |
| 6 | 6 | 12 | 12 | 15 |
| 7 | 9 | 15 | 16 | 18 |
| 8 | 12 | 18 | 21 | 24 |
| 9 | 18 | 21 | 27 | 28 |
| 10 | 18 | 26 | 31 | 33 |
| 11 | 21 | 30 | 36 | 40 |
| 12 | 27 | 36 | 40 | 48 |
| 13 | 30 | 39 | 45 | 53 |
| 14 | 36 | 44 | 52 | 60 |
| 15 | 45 | 51 | 60 | 66 |
| 16 | 45 | 57 | 64 | 72 |

### Reproduce v0.2.0

Use Bash, Python 3.10+, a C++17 compiler, Git and [elan](https://github.com/leanprover/elan). The two Lake manifests pin distinct dependencies. From the repository root on Linux, run

```sh
sha256sum --strict -c SHA256SUMS
./verify_compute.sh
(cd lean/camp5 && lake exe cache get Mathlib)
(cd lean/consecutive_two && lake exe cache get Mathlib)
./verify_lean.sh
```

The compute command runs the original verifiers and all three packets, including planted failures and restored controls. Expected violation messages appear during self-tests. For one Lean project, use `./verify_lean.sh camp5` or `./verify_lean.sh consecutive_two`. Each runs a build, kernel replay with `leanchecker`, a dependency revision check and an axiom audit permitting only `propext`, `Classical.choice` and `Quot.sound`.

## Original high-book results (v0.1.0)

The original proofs and dual verification below concern the regime $r=n-1-s$, where $r$ changes with $n$. The Python and C++ verifiers and their constants are unchanged.

> **Prior Extremal Literature & Novelty Qualification:** We do **not** claim the exact closed forms for $s = 3, 4, 5$ as new results in extremal graph theory. In the unconstrained book-Turán setting $\mathrm{ex}(n, B_p)$ (maximum edges in an $n$-vertex graph avoiding the $p$-page book $B_p = K_2 + \overline{K}_p$, initiated by Bollobás and Erdős 1975/1976), **Qiao and Zhan** (`arXiv:2001.11723`, 2020) determined $\mathrm{ex}(p+2, B_p)$ ($s=1$) and $\mathrm{ex}(p+3, B_p)$ ($s=2$), and **Yan and Zhan** (`arXiv:2010.09973`, *Indian J. Pure Appl. Math.* 56 (2025), 140–149, published online July 2023) already determined **$\mathrm{ex}(p+4, B_p)$ ($s=3$), $\mathrm{ex}(p+5, B_p)$ ($s=4$), and $\mathrm{ex}(p+6, B_p)$ ($s=5$)** (matching our formulas for $s = 3, 4, 5$, modulo a small-case discrepancy at $p = 10, n = 16$ noted below). In addition, minimum edge counts under the complement neighborhood-union condition $\delta_2^i(H) = \min_{uv \notin E(H)} |N_H(u) \cup N_H(v)| \ge s$ have an older extremal literature (e.g., Erdős–Faudree–Rousseau 1994, *Discrete Math.* 127, 139–152), which we have not exhaustively surveyed for further overlapping special cases. Note that Erdős #600 imposes the extra condition that every edge of $G$ lies in at least one triangle (so $M_{p-1}(n) \le \mathrm{ex}(n, B_p)$); our self-contained complement proofs and primal verifiers establish that equality $M_{n-2-s}(n) = \mathrm{ex}(n, B_{n-1-s})$ holds across these regimes (and note that at $n = 16, s = 5$, i.e. $p = 10$, our verified $B_{10}$-free graph $G = \overline{K_3 \cup J_{13}}$ has $97$ edges, whereas Yan & Zhan's preprint remark listed $\mathrm{ex}(16, B_{10}) = 96$ — worth checking against the published 2025 text).

## Definitions & Complement Reformulation

Let $M_k(n)$ be the maximum number of edges in an $n$-vertex simple graph $G$ in which every edge lies in at least $1$ and at most $k$ triangles, so that Erdős's threshold function is $e(n, r) = M_{r-1}(n) + 1$.

Setting $k = n - 2 - s$ (so $r = n - 1 - s$) and passing to the complement $H = \overline{G}$:
- An edge $(u, v) \in E(G)$ is a non-edge $(u, v) \notin E(H)$, and the number of triangles in $G$ containing $(u, v)$ is
  $$|N_G(u) \cap N_G(v)| = (n - 2) - |N_H(u) \cup N_H(v)|.$$
- Therefore $G$ is admissible for book bound $k = n - 2 - s$ if and only if every non-edge $(u, v) \notin E(H)$ satisfies
  $$s \le |N_H(u) \cup N_H(v)| \le n - 3.$$
- Writing $h_s(n) = \min |E(H)|$ over all such $n$-vertex graphs $H$, we have the exact identity
  $$M_{n - 2 - s}(n) = \binom{n}{2} - h_s(n), \qquad e(n, n - 1 - s) = \binom{n}{2} - h_s(n) + 1.$$

The Erdős Problem a Day working report (28 Jul 2026) recorded closed forms for $s = 1$ ($r = n - 2$) and $s = 2$ ($r = n - 3$); David Balsa (`me24gk`, 24 Dec 2026) and jartox11 (`cuy75w`, 21 Dec 2026) determined the full finite rows for $n = 12$ and $n = 11$. Here we give short self-contained complement proofs for the general bounds across all $s \ge 1$ and the complete exact closed forms for $s = 3, 4, 5$ under Erdős #600's triangle-coverage constraint (paralleling the unconstrained book-Turán determinations of Qiao–Zhan 2020 and Yan–Zhan 2020/2025).

## Main Theorems

### Theorem 1 (Universal Lower Bounds & Infinitely Many Exact Closed Forms for All $s \ge 1$)

Let $t \ge 1$.
1. **Even $s = 2t$:** For every $n \ge 2t$,
   $$h_{2t}(n) \ge \left\lceil \frac{t n}{2} \right\rceil.$$
   Equality holds for every $n \equiv 0 \pmod{t + 1}$ with $n \ge 2t + 3$, attained by $H = \frac{n}{t+1} K_{t+1}$ (so $G$ is the balanced complete multipartite graph with parts of size $t + 1$).
2. **Odd $s = 2t - 1$:** For every $n \ge 2t + 1$,
   $$h_{2t - 1}(n) \ge \left\lceil \frac{t(n - 1)}{2} \right\rceil.$$
   Equality holds for every $n \equiv t \pmod{t + 1}$ with $n \ge 2t + 3$, attained by $H = K_t \cup \frac{n - t}{t + 1} K_{t + 1}$, and more generally whenever $n - t$ admits a $t$-regular $C_4$-free graph.

**Proof.** Let $d = \delta(H)$ and pick $u \in V(H)$ of degree $d$. Set $S = \{u\} \cup N_H(u)$ ($|S| = d + 1$). Every $v \notin S$ is non-adjacent to $u$, so $|N_H(v) \setminus N_H(u)| \ge s - d$, hence $\deg_H(v) \ge (s - d) + |N_H(v) \cap S|$. Summing degrees over $S$ (at least $d(d + 1)$) and $V \setminus S$ yields
$$2|E(H)| \ge d(d + 1) + (n - d - 1)(s - d).$$
- For $s = 2t$: if $d \ge t$, $2|E(H)| \ge tn$ directly; if $0 \le d \le t - 1$, then
  $$d(d + 1) + (n - d - 1)(2t - d) - tn = (t - d)(n - 2d - 2) \ge 0 \quad \forall n \ge 2t.$$
- For $s = 2t - 1$: if $d \ge t$, $2|E(H)| \ge tn > t(n - 1)$; if $d = t - 1$, the bound is literally $t(t - 1) + (n - t)t = t(n - 1)$; if $0 \le d \le t - 2$, then $(t - 1 - d)n + (d + 1)(2d - 2t + 1) + t \ge 0$ for all $n \ge 2t + 1$.
For the constructions, every non-edge $(x, y)$ of $\frac{n}{t+1} K_{t+1}$ has $|N_H(x) \cup N_H(y)| = 2t \le n - 3$, and every non-edge of $K_t \cup R$ ($R$ $t$-regular, $C_4$-free) has $|N_H(x) \cup N_H(y)| \in \{2t - 1, 2t\} \subseteq [2t - 1, n - 3]$. $\blacksquare$

**Corollary (Alternating Constant vs. Linear Gaps).** Along every arithmetic progression $n \equiv 0 \pmod{t+1}$ (and $n \equiv t \pmod{t+1}$), consecutive threshold gaps $e(n, k+1) - e(n, k) = h_{s+1}(n) - h_s(n)$ alternate between $O(t)$ (from $s = 2t-1$ to $2t$) and $\frac{n}{2} - O(t) = \Theta(n)$ (from $s = 2t$ to $2t+1$).

---

### Theorem 2 (Complete Exact Closed Form for $s = 3$, i.e. $e(n, n - 4)$)

For every $n \ge 7$,
$$h_3(n) = n - 1, \qquad M_{n-5}(n) = \binom{n}{2} - n + 1, \qquad e(n, n - 4) = \binom{n}{2} - n + 2.$$
- **Lower bound:** Theorem 1 ($t = 2$, $n \ge 5$) gives $h_3(n) \ge n - 1$.
- **Upper bound:** $H = K_2 \cup C_{n-2}$ has $n - 1$ edges; since $n - 2 \ge 5$, $C_{n-2}$ is $C_4$-free, so every non-edge has $|N_H(x) \cup N_H(y)| \in \{3, 4\} \subseteq [3, n - 3]$. (Sharp: $h_3(6) = 6 > 5$.) $\blacksquare$

---

### Theorem 3 (Complete Exact Closed Form for $s = 4$, i.e. $e(n, n - 5)$)

For every $n \ge 8$,
$$h_4(n) = \begin{cases} n & \text{if } n \equiv 0 \pmod 3 \;\; (n \ge 9), \\ n + 2 & \text{if } n \not\equiv 0 \pmod 3 \;\; (n \ge 8). \end{cases}$$

**Proof.**
- **Constructions:**
  - $n \equiv 0 \pmod 3$ ($n \ge 9$): $H = \frac{n}{3} K_3$ ($n$ edges).
  - $n \equiv 1 \pmod 3$ ($n \ge 10$): $H = K_4 \cup \frac{n-4}{3} K_3$ ($n + 2$ edges).
  - $n \equiv 2 \pmod 3$ ($n \ge 8$): $H = H_8^* \cup \frac{n-8}{3} K_3$ ($n + 2$ edges), where $H_8^*$ is the 8-vertex, 10-edge graph obtained from $C_4 = (0,1,2,3)$ by adding two paths $0{-}4{-}5{-}2$ and $1{-}6{-}7{-}3$. Every non-edge of $H_8^*$ has $|N(x) \cup N(y)| \in \{4, 5\}$ (verified directly in `verify.py` and `verify_independent.cpp`), and $\delta(H_8^*) = 2$, so disjoint union with $K_3$'s preserves $|N(x) \cup N(y)| \in [4, n - 3]$.
- **Lower bound for $3 \nmid n$ ($n \ge 8$):**
  - If $\delta(H) = 0$: $2|E(H)| \ge 4(n - 1) \implies |E(H)| \ge 2n - 2 > n + 2$.
  - If $\delta(H) = 1$: picking $u$ of degree $1$ with neighbor $w$ of degree $d \ge 1$, every $v \notin \{u, w\}$ has $|N(v) \setminus \{w\}| \ge 3$, so $2|E(H)| \ge 1 + d + 4(d - 1) + 3(n - 1 - d) = 3n + 2d - 6 \ge 3n - 4 \implies |E(H)| \ge \lceil (3n - 4)/2 \rceil \ge n + 2$ for all $n \ge 8$.
  - If $\delta(H) \ge 2$: call any vertex of degree $2$ *light*. If a light vertex $u$ and a non-neighbor $v$ share a neighbor, then $4 \le |N(u) \cup N(v)| \le 2 + \deg(v) - 1$, forcing $\deg(v) \ge 3$. Hence **no two non-adjacent light vertices can share a neighbor**. Consider any connected component $C$ of $H$ on $c$ vertices:
    - If $|E(C)| = c$, $C$ is a cycle $C_c$; for $c \ge 4$, vertices at distance $2$ are non-adjacent light vertices sharing a neighbor, contradiction. Thus $C = K_3$ ($3 \mid c$).
    - If $|E(C)| = c + 1$, then $\sum_{v \in C} (\deg(v) - 2) = 2$, so either:
      1. one vertex $w$ has degree $4$ and all others are light: $N(w)$ is a clique of $4$ light vertices, contradicting $\deg = 2$; or
      2. two vertices $w_1, w_2$ have degree $3$ and all others are light: if $w_1 \not\sim w_2$, the $3$ light neighbors of $w_1$ must be pairwise adjacent, contradicting $\deg = 2$; if $w_1 \sim w_2$, the $2$ light neighbors of each $w_i$ must be adjacent, forcing $C$ to be two $K_3$'s joined by an edge ($c = 6$, so $3 \mid c$).
    Thus every component $C$ with $3 \nmid |V(C)|$ has $|E(C)| \ge |V(C)| + 2$. Since $3 \nmid n$, at least one component has $3 \nmid |V(C)|$, yielding $|E(H)| \ge n + 2$. $\blacksquare$

---

### Theorem 4 (Complete Exact Closed Form for $s = 5$, i.e. $e(n, n - 6)$, for All $n \ge 10, n \ne 12$)

For every integer $n \ge 10$ with $n \ne 12$,
$$h_5(n) = \left\lceil \frac{3(n - 1)}{2} \right\rceil, \qquad M_{n - 7}(n) = \binom{n}{2} - \left\lceil \frac{3(n - 1)}{2} \right\rceil,$$
whereas $h_5(12) = 18$ (matching David Balsa's verified $M_5(12) = 48$).

- **Lower bound:** Theorem 1 ($t = 3$, $n \ge 7$) gives $h_5(n) \ge \lceil 3(n - 1)/2 \rceil$.
- **Exact constructions across all 4 residue classes mod 4:**
  - $n \equiv 3 \pmod 4$ ($n \ge 11$): $K_3 \cup \frac{n - 3}{4} K_4$.
  - $n \equiv 1 \pmod 4$ ($n \ge 13$): $K_3 \cup \text{Petersen} \cup \frac{n - 13}{4} K_4$.
  - $n \equiv 2 \pmod 4$ ($n \ge 10$): $K_3 \cup J_7 \cup \frac{n - 10}{4} K_4$, where $J_7$ is an explicit 7-vertex, 11-edge graph with degrees $(3^6, 4)$.
  - $n \equiv 0 \pmod 4$ ($n \ge 16$): $K_3 \cup J_{13} \cup \frac{n - 16}{4} K_4$, where $J_{13}$ is an explicit 13-vertex, 20-edge graph with degrees $(3^{12}, 4)$. $\blacksquare$

## Exact High-Book Values for $n = 13$ and $n = 14$ (Erdős #600 Table)

Theorems 2–4 determine 6 exact cells of the $n = 13$ row and 6 exact cells of the $n = 14$ row for Erdős #600 (extending `me24gk`'s $n = 12$ table; all values through $n = 14$ were also independently confirmed by SAT in EPAD review):
- **$n = 13$:** $M_{11}(13) = 78$, $M_{10}(13) = 72$, $M_9(13) = 70$, $M_8(13) = 66$, $M_7(13) = 63$, $M_6(13) = 60$.
- **$n = 14$:** $M_{12}(14) = 91$, $M_{11}(14) = 84$, $M_{10}(14) = 84$, $M_9(14) = 78$, $M_8(14) = 75$, $M_7(14) = 71$.

## Reproduction & Dual Verification

```sh
# 1. Primary stdlib-only Python verifier (< 1s, direct primal triangle counts)
python3 verify.py

# 2. Direction-aware negative-control self-test
python3 verify.py --self-test

# 3. Independent portable C++17 triple-loop primal verifier (< 0.1s)
g++ -O3 -std=c++17 verify_independent.cpp -o verify_independent
./verify_independent
```

## Credits & References

- **P. Erdős** (1987), *Some problems on finite and infinite graphs* (Problem #600, `erdosproblems.com/600`, OEIS A400028).
- **B. Bollobás and P. Erdős** (1975/1976), *Unsolved problems*, Proc. 5th British Combinatorial Conf., 678–696; **C. S. Edwards** (1977) and **N. G. Khadžiivanov and V. Nikiforov** (1979), *C. R. Acad. Bulgare Sci.* 32(10), 1315–1318 (book Turán conjecture $\mathrm{ex}(n, B_{\lceil n/6 \rceil}) \le \lfloor n^2/4 \rfloor$).
- **I. Z. Ruzsa and E. Szemerédi** (1978), triple systems with no six points carrying three triangles ($e(n, r) = o(n^2)$ for fixed $r$).
- **P. Erdős, R. J. Faudree, and C. C. Rousseau** (1994), *Extremal problems and generalized degrees*, *Discrete Math.* 127, 139–152 (complement neighborhood-union / generalized independent degree $\delta_2^i$ extremal problems; see also Faudree–Gould–Jacobson–Lesniak–Schelp).
- **P. Qiao and X. Zhan** (2020), *On a problem of Erdős about graphs whose size is the Turán number plus one*, [`arXiv:2001.11723`](https://arxiv.org/abs/2001.11723) (exact $\mathrm{ex}(p+2, B_p)$ and $\mathrm{ex}(p+3, B_p)$).
- **J. Yan and X. Zhan** (2020/2025), *The Turán number of book graphs*, [`arXiv:2010.09973`](https://arxiv.org/abs/2010.09973), *Indian J. Pure Appl. Math.* 56 (2025), 140–149, `doi:10.1007/s13226-023-00467-2` (exact $\mathrm{ex}(p+4, B_p)$, $\mathrm{ex}(p+5, B_p)$, and $\mathrm{ex}(p+6, B_p)$).
- **Erdős Problem a Day** working report (`erdosproblemaday.com/report/600`, 28 Jul 2026): exact $e(n, r)$ through $n = 10$ and closed forms for $r = n - 2$ and $r = n - 3$.
- **Juanfran Alcántara** (`grz42y`, 20 Dec 2026), **jartox11** (`xnx5kb`, 21 Dec 2026; `cuy75w` on #80 for $n = 11$), and **David Balsa** (`me24gk`, 24 Dec 2026, exact $n = 12$ row).
