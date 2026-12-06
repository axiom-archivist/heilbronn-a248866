#!/usr/bin/env python3
"""Second independent exact-integer verifier for OEIS A248866 witnesses.

Shares zero code with verify_cross.py. Cross-checks every triple with:
  1. Shoelace formula: |x1(y2-y3) + x2(y3-y1) + x3(y1-y2)|
  2. Exact integer Heron formula: 16*A^2 = 4*a^2*b^2 - (a^2 + b^2 - c^2)^2
  3. Direct lattice-point Pick's theorem audit on minimal triangles (n=16, 32)
  4. Algebraic 4-cube zonotope identity for S_16
  5. Verbatim OEIS A248866 calibration examples (a(3)=4, a(6)=6, a(8)>=4, a(8)=6)
  6. D_4 stabilizer symmetry orders and SHA-256 verification against witnesses/SHA256SUMS
"""
import hashlib
import itertools
import math
from collections import Counter
from pathlib import Path

ROOT = Path(__file__).resolve().parent.parent


def shoelace_2area(a, b, c):
    return abs(a[0] * (b[1] - c[1]) + b[0] * (c[1] - a[1]) + c[0] * (a[1] - b[1]))


def heron_16area2(a, b, c):
    ab = (a[0] - b[0]) ** 2 + (a[1] - b[1]) ** 2
    bc = (b[0] - c[0]) ** 2 + (b[1] - c[1]) ** 2
    ca = (c[0] - a[0]) ** 2 + (c[1] - a[1]) ** 2
    return 4 * ab * bc - (ab + bc - ca) ** 2


def picks_2area_bruteforce(a, b, c):
    """Count interior lattice points directly inside the bounding box."""
    def orient(p, q, r):
        return (q[0] - p[0]) * (r[1] - p[1]) - (q[1] - p[1]) * (r[0] - p[0])

    s = orient(a, b, c)
    assert s != 0
    if s < 0:
        b, c = c, b
    xmin = min(a[0], b[0], c[0])
    xmax = max(a[0], b[0], c[0])
    ymin = min(a[1], b[1], c[1])
    ymax = max(a[1], b[1], c[1])
    interior = 0
    for x in range(xmin + 1, xmax):
        for y in range(ymin + 1, ymax):
            p = (x, y)
            if orient(a, b, p) > 0 and orient(b, c, p) > 0 and orient(c, a, p) > 0:
                interior += 1
    boundary = (
        math.gcd(abs(b[0] - a[0]), abs(b[1] - a[1]))
        + math.gcd(abs(c[0] - b[0]), abs(c[1] - b[1]))
        + math.gcd(abs(a[0] - c[0]), abs(a[1] - c[1]))
    )
    return 2 * interior + boundary - 2, interior, boundary


def d4_order(pts_set, n):
    m = n - 1
    ops = [
        lambda x, y: (x, y),
        lambda x, y: (m - y, x),
        lambda x, y: (m - x, m - y),
        lambda x, y: (y, m - x),
        lambda x, y: (y, x),
        lambda x, y: (m - x, y),
        lambda x, y: (m - y, m - x),
        lambda x, y: (x, m - y),
    ]
    return sum(1 for f in ops if {f(x, y) for x, y in pts_set} == pts_set)


def load_witness(path):
    pts = []
    declared_n = None
    for raw in path.read_text().splitlines():
        line = raw.strip()
        if not line or line.startswith("#"):
            continue
        if line.startswith("n="):
            declared_n = int(line.split("=", 1)[1])
            continue
        x, y = map(int, line.split())
        pts.append((x, y))
    assert declared_n == len(pts), f"{path}: declared n={declared_n} != {len(pts)}"
    return declared_n, pts


def audit_config(label, n, pts, expected_min_2area, check_picks=False):
    assert len(pts) == n, f"{label}: wrong count"
    assert len(set(pts)) == n, f"{label}: duplicate points"
    assert all(0 <= x < n and 0 <= y < n for x, y in pts), f"{label}: out of range"

    hist = Counter()
    min_tris = []
    for a, b, c in itertools.combinations(pts, 3):
        s2 = shoelace_2area(a, b, c)
        h16 = heron_16area2(a, b, c)
        assert h16 == 4 * s2 * s2, f"{label}: Shoelace/Heron mismatch on {(a, b, c)}"
        hist[s2] += 1
        if s2 == expected_min_2area:
            min_tris.append((a, b, c))

    total = sum(hist.values())
    assert total == math.comb(n, 3)
    ma = min(hist)
    assert ma == expected_min_2area, f"{label}: expected {expected_min_2area}, got {ma}"

    if check_picks:
        for tri in min_tris:
            p2, i_cnt, b_cnt = picks_2area_bruteforce(*tri)
            assert p2 == ma, f"{label}: Pick mismatch {p2} vs {ma} on {tri}"

    sym = d4_order(set(pts), n)
    norm = ma / (2 * (n - 1) ** 2)
    bdy = sum(1 for x, y in pts if x in (0, n - 1) or y in (0, n - 1))
    print(
        f"PASS [{label}] n={n}, min(2*Area)={ma} (mult={hist[ma]}), "
        f"triples={total}, bdy={bdy}, |Stab_D4|={sym}, norm_area={norm:.8f}"
    )
    if check_picks:
        print(f"     Pick's theorem brute-force verified on all {len(min_tris)} minimal triangles.")


def main():
    print("=== 1. OEIS A248866 Verbatim %e Calibration ===")
    audit_config("OEIS a(3)", 3, [(1, 0), (0, 2), (2, 2)], 4)
    audit_config("OEIS a(6)", 6, [(2, 0), (5, 0), (0, 2), (5, 3), (0, 5), (3, 5)], 6)
    audit_config(
        "OEIS a(8) non-opt",
        8,
        [(5, 0), (7, 0), (0, 2), (2, 2), (0, 5), (2, 5), (5, 7), (7, 7)],
        4,
    )
    audit_config(
        "OEIS a(8) opt",
        8,
        [(2, 0), (5, 0), (0, 2), (7, 2), (0, 5), (7, 5), (2, 7), (5, 7)],
        6,
    )

    print("\n=== 2. New Lower-Bound Witnesses ===")
    checksums = {}
    sums_path = ROOT / "witnesses" / "SHA256SUMS"
    for raw in sums_path.read_text().splitlines():
        line = raw.strip()
        if not line:
            continue
        digest, relpath = line.split(None, 1)
        checksums[relpath] = digest

    specs = [
        ("a(14) >= 6", ROOT / "witnesses" / "a248866_n14_t6.txt", 14, 6, False),
        ("a(16) >= 8", ROOT / "witnesses" / "a248866_n16_t8.txt", 16, 8, True),
        ("a(20) >= 7", ROOT / "witnesses" / "a248866_n20_t7.txt", 20, 7, False),
        ("a(32) >= 7", ROOT / "witnesses" / "a248866_n32_t7.txt", 32, 7, True),
    ]
    assert set(checksums.keys()) == {str(p.relative_to(ROOT)) for _, p, _, _, _ in specs}, (
        "SHA256SUMS entries do not match audited witness list"
    )
    for label, path, exp_n, exp_ma, do_picks in specs:
        n, pts = load_witness(path)
        assert n == exp_n
        rel = str(path.relative_to(ROOT))
        sha = hashlib.sha256(path.read_bytes()).hexdigest()
        assert sha == checksums[rel], f"SHA-256 mismatch for {rel}: {sha} != {checksums[rel]}"
        audit_config(label, n, pts, exp_ma, check_picks=do_picks)
        print(f"     SHA-256 ({path.name}): {sha} [matches witnesses/SHA256SUMS]")

    print("\n=== 3. Algebraic 4-Cube Zonotope Identity for S_16 ===")
    _, pts16 = load_witness(ROOT / "witnesses" / "a248866_n16_t8.txt")
    zono16 = {
        (5 * b1 + 1 * b2 + 9 * b3, 1 - 1 * b1 + 5 * b2 + 9 * b4)
        for b1 in (0, 1)
        for b2 in (0, 1)
        for b3 in (0, 1)
        for b4 in (0, 1)
    }
    assert set(pts16) == zono16
    print("PASS: S_16 == (0,1) + {0,1}(5,-1) + {0,1}(1,5) + {0,1}(9,0) + {0,1}(0,9)")


if __name__ == "__main__":
    main()
