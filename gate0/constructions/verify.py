"""Finite tests of the diameter-two completion, disjointness lift and deletion bound."""
from collections import Counter
import hashlib
from itertools import combinations, product
import json
from math import comb, gcd
from pathlib import Path
from random import Random
import sys


def require(ok, case):
    if not ok:
        print("VIOLATION:", case)
        raise SystemExit(10)


def connect(g, u, v):
    require(u != v and v not in g[u], ("loop or repeat", u, v))
    g[u].add(v)
    g[v].add(u)


def stats(g, book, minimum):
    edges, other = Counter(), Counter()
    digest = hashlib.sha256()
    for u, nu in enumerate(g):
        for v in range(u + 1, len(g)):
            c = len(nu & g[v])
            if v in nu:
                require(c == book, ("edge book", u, v, c, book))
                edges[c] += 1
                digest.update(f"{u},{v}\n".encode())
            else:
                require(c >= minimum, ("nonedge lower bound", u, v, c, minimum))
                other[c] += 1
    require(edges and other, "empty test domain")
    return dict(n=len(g), edges=sum(edges.values()), book=book, minimum=min(other),
                digest=digest.hexdigest())


def kneser(power, copies):
    alphabet = [sum(1 << x for x in p) for p in combinations(range(6), 2)]
    labels = list(product(alphabet, repeat=power)) * copies
    g = [set() for _ in labels]
    for u, v in combinations(range(len(g)), 2):
        if all(a & b == 0 for a, b in zip(labels[u], labels[v])):
            connect(g, u, v)
    return g


def completion(n, q, k, seed):
    # Disjoint triangles, with isolates when n is not divisible by three.
    rng = Random(seed)
    rows = []
    for _ in range(k):
        rows.append([c for _ in range((n + 2) // 3) for c in rng.sample(range(q), 3)][:n])
    full = set(range(q))
    for x, y in combinations(range(n), 2):
        expected = full - {0} if x // 3 == y // 3 and x // 3 < n // 3 else full
        require({(row[x] - row[y]) % q for row in rows} == expected, ("columns", x, y))
    for a, b in combinations(rows, 2):
        require({(x-y) % q for x, y in zip(a, b)} == full, "row separation")
    marker = n*q + k*q + k*n
    g = [set() for _ in range(marker + 1)]
    for base in range(0, n-2, 3):
        for x, y in combinations(range(base, base+3), 2):
            for t in range(q):
                connect(g, q*x+t, q*y+t)
    for i, row in enumerate(rows):
        for x in range(n):
            a = (n+k)*q + i*n + x
            connect(g, a, marker)
            if i % 2 == 0:
                connect(g, a, (n+k)*q + (i+1)*n + (x+1) % n)
            for t in range(q):
                h = (n+i)*q + (row[x]+t) % q
                connect(g, x*q+t, h)
                connect(g, a, h)
                connect(g, a, x*q+t)
    require(min(map(len, g)) >= min(2*k, 2*q+2, 2*n, n*k), "completion degrees")
    # Bit sets keep the all-pairs check small even on older Python versions.
    masks = [sum(1 << v for v in s) for s in g]
    for x, a in enumerate(masks):
        for y in range(x):
            z = a & masks[y]
            if not z or (y in g[x] and z & (z-1)):
                require(False, ("completion", x, y))
    m = sum(map(len, g)) // 2
    require(m == 3*(n//3)*q + 3*n*k*q + 3*n*k//2, "completion edge count")
    return dict(n=len(g), edges=m, min_degree=min(map(len, g)),
                labels=hashlib.sha256(json.dumps(rows).encode()).hexdigest())


def incidence_test():
    # A finite analogue of two triangles meeting at their center. All two-subsets of
    # the six ground points give a 15 by 15 disjointness matrix.
    # Check the two common-neighborhood systems after a permutation.
    g = kneser(1, 1)
    perm = list(range(15))
    Random(600).shuffle(perm)
    rows = [{perm[x] for x in row} for row in g]
    hist = Counter(len(a & b) for a in g for b in rows)
    require(sum(hist.values()) == 225 and sum(k*v for k,v in hist.items()) == 540,
            "permuted incidence expectation")
    for d in (2, 3, 5, 10, 20, 32, 64, 128, 512):
        L, D = comb(3*d, d), comb(2*d, d)
        require(L <= 8**d and D*(2*d+1) >= 4**d, ("binomial rates", d))
        if d >= 32:
            # exp(-a) <= 2^(-floor(a)). Bound the logarithm of the union count.
            ceiling = 2*d**3 + (3*d)*(d+2)
            require((D-d)*(D-d)//L > ceiling, ("lift union bound", d))
    return dict(sorted(hist.items()))


def sphere_test():
    for d, m in [(2, 3), (3, 3), (4, 4)]:
        pts = list(product(range(m), repeat=d))
        radius = Counter(sum(x*x for x in p) for p in pts).most_common(1)[0][0]
        sphere = {p for p in pts if sum(x*x for x in p) == radius}
        require(len(sphere)*(d*m*m+1) >= m**d, "sphere density")
        for a, b in combinations(sphere, 2):
            require(not all((x+y) % 2 == 0 for x, y in zip(a,b)) or
                    tuple((x+y)//2 for x, y in zip(a,b)) not in sphere, "midpoint")
        for a in pts:
            err = sum(x*x for x in a)-radius
            require((a in sphere) == all(err % p == 0 for p in range(2, 4*d*d+1)),
                    ("residue test", a))
    for d in (2, 3, 4, 8, 16, 32, 64):
        L = 1
        for p in range(2, 4*d*d+1):
            L = L*p//gcd(L, p)
        require(L > d*d**(2*d), ("lcm", d))


def extraction_test():
    # In a uniform blowup of a triangle each retained edge loses a page.
    g = [set() for _ in range(6)]
    for x, y in combinations(range(6), 2):
        if x//2 != y//2:
            connect(g, x, y)
    edges = [(x,y) for x in range(6) for y in g[x] if x < y]
    best = 0
    for bits in range(1 << len(edges)):
        h = [set() for _ in g]
        taken = [(x,y) for i,(x,y) in enumerate(edges) if bits >> i & 1]
        for x, y in taken:
            connect(h, x, y)
        if all(len(h[x] & h[y]) == 1 for x, y in taken):
            require(len(taken) <= 4*(len(edges)-len(taken)), "deletion charge")
            best = max(best, len(taken))
    require(best == 6, ("octahedral control", best))
    return best


def subcubic_test():
    # Labeled representations with six vertices, no symmetry reduction.
    vertices = range(6)
    pairs = list(combinations(vertices, 2))
    tested = tight = 0
    for bits in range(1 << len(pairs)):
        g = [0]*6
        for i, (u, v) in enumerate(pairs):
            if bits >> i & 1:
                g[u] |= 1 << v
                g[v] |= 1 << u
        degrees = [bin(s).count("1") for s in g]
        if max(degrees) > 3:
            continue
        tested += 1
        best = (0, 0, 0)
        for mask in range(1, 64):
            size = bin(mask).count("1")
            if size < best[0]:
                continue
            cost = 0
            for u, s in enumerate(g):
                if mask >> u & 1:
                    if mask & s:
                        break
                    cost += degrees[u]
                elif degrees[u] == 3 and mask & s == s:
                    break
            else:
                best = max(best, (size, -cost, mask))
        size, negcost, mask = best
        outside = [i for i in vertices if not mask >> i & 1]
        cnt = Counter(bin(g[i] & mask).count("1") for i in outside)
        slack = cnt[2] - cnt[0]
        deficit = sum(3-degrees[i] for i in outside)
        value = 18-sum(degrees)//2
        require(slack >= 0 and deficit <= 2*(3*size+negcost)+slack, ("exchange", bits))
        require(value+slack <= 6*size, ("half", bits))
        tight += value == 6*size
    require(tested == 12068, "subcubic suite")
    return [tested, tight]


def clone_test():
    # Run both types of deletion, clone distant vertices, then count directly.
    # A complete tripartite graph and the tetrahedron separate the cases.
    cases = []
    for side in (1, 2, 3):
        n = 4 if side == 1 else 3*side
        g = [set() for _ in range(5*n)]
        for u, v in combinations(range(len(g)), 2):
            if u//n == v//n and u//side != v//side:
                connect(g, u, v)
        group = [0,1,2] if side == 1 else [0,side]
        deleted = group + [n+x for x in group]
        centers = [2*n, 3*n] + ([4*n] if side == 1 else [])
        # Use a fresh component for each cloned vertex to avoid joint pages.
        g.extend(set() for _ in range(n*len(centers)))
        for u in range(5*n, len(g)):
            for v in range(5*n, u):
                if u//n == v//n and u//side != v//side:
                    connect(g, u, v)
        centers += [5*n+i*n for i in range(len(centers))]
        original = stats(g, max(2, side), 0)["edges"]
        hosts = list(range(len(g)))
        for u,v in zip(deleted,centers):
            hosts[u] = v
        h = [set() for _ in hosts]
        for x, y in combinations(range(len(g)), 2):
            if hosts[y] in g[hosts[x]]:
                connect(h, x, y)
        gain = sum(map(len, h))//2 - original
        require(gain == len(group)*(len(group)-1), ("clone gain", side))
        require(all(1 <= len(h[u] & h[v]) <= max(2,side)+1
                    for u in range(len(g)) for v in h[u]), ("clone book", side))
        cases.append(gain)
    return cases


def augmentation_test():
    seen = Counter()
    pairs = list(combinations(range(6), 2))
    for mask in range(1 << len(pairs)):
        g = [set() for _ in range(6)]
        for idx,(u,v) in enumerate(pairs):
            if mask >> idx & 1:
                g[u].add(v)
                g[v].add(u)
        books = {(u,v): len(g[u] & g[v]) for u,v in pairs if v in g[u]}
        if not books or min(books.values()) == 0:
            continue
        r = max(books.values())+1
        delta = max(map(len, g))
        light = [(u,v) for u,v in pairs if v not in g[u] and 1 <= len(g[u] & g[v]) <= r]
        def gain(add):
            h = [row.copy() for row in g]
            for u,v in add:
                connect(h,u,v)
            require(all(1 <= len(h[u] & h[v]) <= r for u in range(6) for v in h[u]),
                    ("augmentation", mask, add))
            return len(add)
        best = 0
        for x in range(6):
            used = set()
            leaves = set()
            for u,v in light:
                if x not in (u,v):
                    continue
                y = u+v-x
                if g[y] & (used | leaves):
                    continue
                leaves.add(y)
                used |= g[x] & g[y]
            best = max(best, gain([(x,y) for y in sorted(leaves)]))
        ends, old, match = set(), set(), []
        for u,v in light:
            cherry = {tuple(sorted((a,z))) for a in (u,v) for z in g[u] & g[v]}
            if u not in ends and v not in ends and not old & cherry:
                match.append((u,v))
                ends.update((u,v))
                old |= cherry
        best = max(best, gain(match))
        require(len(light) <= 2*best*best*(1+(r+1)*delta)+4*r*delta*best, "light count")
        for u,v in books:
            for x in range(6):
                if x not in (u,v) and not g[x] & (g[u] | g[v] | {u,v}):
                    gain([(x,u),(x,v)])
                    seen["zero"] += 1
        seen["graphs"] += 1
    return dict(seen)



def main():
    if "--self-test" in sys.argv:
        limit = 3 if "--control" in sys.argv else 4
        stats(kneser(1, 1), 1, limit)
        print("CONTROL_OK")
        return
    results = [stats(kneser(k,b), b, 3*b) for k,b in ((1,1),(2,1),(1,2),(2,2),(1,3))]
    for r, (k,b) in zip(results, ((1,1),(2,1),(1,2),(2,2),(1,3))):
        require(r["edges"]*2 == b*b*90**k and r["minimum"] == 3*b, "tensor totals")
    require(results[1]["edges"] > 8*results[1]["n"], "linear barrier")
    sphere_test()
    data = dict(augment=augmentation_test(), subcubic=subcubic_test(), clone=clone_test(), tensor=results, completion=completion(45, 5, 54, 600),
                incidence=incidence_test(), retained=extraction_test())
    require(data["augment"]["graphs"] == 6114, "augmentation suite")
    print(json.dumps(data, sort_keys=True))
    print("tensor edge/vertex ratio = 4050/225 = %.3f" % (results[1]["edges"]/results[1]["n"]))
    constants = dict(order=results[1]["n"], size=results[1]["edges"],
                     vertices=data["completion"]["n"], subcubic=data["subcubic"][0], retained=data["retained"])
    if "--emit" in sys.argv:
        manifest = dict(script="verify.py", script_sha256=hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
                        constants={k: str(v) for k, v in constants.items()})
        Path("constants.json").write_text(json.dumps(manifest, indent=2) + "\n")


if __name__ == "__main__":
    main()
