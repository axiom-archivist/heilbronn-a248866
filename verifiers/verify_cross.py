#!/usr/bin/env python3
"""Independent exact-integer verifier for OEIS A248866 (Discrete Heilbronn):
n distinct points in {0, ..., n-1}^2 maximizing minimum twice-area |(x2-x1)(y3-y1)-(x3-x1)(y2-y1)|.
"""
import itertools
import sys
import time


def verify(n, pts):
    t0 = time.perf_counter()
    if len(pts) != n:
        return False, None, f"Expected {n} points, got {len(pts)}"
    if len(set(pts)) != n:
        return False, None, "Duplicate point found"
    for x, y in pts:
        if not (isinstance(x, int) and isinstance(y, int)):
            return False, None, f"Non-integer coordinate: {(x, y)}"
        if not (0 <= x < n and 0 <= y < n):
            return False, None, f"Out of range [0, {n-1}]: {(x, y)}"
    min_a2 = None
    min_cnt = 0
    for (x1, y1), (x2, y2), (x3, y3) in itertools.combinations(pts, 3):
        a2 = abs((x2 - x1) * (y3 - y1) - (x3 - x1) * (y2 - y1))
        if min_a2 is None or a2 < min_a2:
            min_a2 = a2
            min_cnt = 1
        elif a2 == min_a2:
            min_cnt += 1
    dt = (time.perf_counter() - t0) * 1000.0
    return True, min_a2, f"VALID: n={n}, min(2*Area)={min_a2} (multiplicity={min_cnt}) in {dt:.2f} ms"


def load_file(path):
    pts = []
    n = None
    with open(path) as f:
        for line in f:
            line = line.strip()
            if not line or line.startswith("#"):
                continue
            if line.startswith("n="):
                n = int(line.split("=", 1)[1])
                continue
            parts = line.replace(",", " ").split()
            pts.append((int(parts[0]), int(parts[1])))
    return (n if n is not None else len(pts)), pts


if __name__ == "__main__":
    if len(sys.argv) != 2:
        print(f"Usage: {sys.argv[0]} [--selftest | <witness_file>]", file=sys.stderr)
        sys.exit(2)
    if sys.argv[1] == "--selftest":
        ok3, a3, m3 = verify(3, [(0, 0), (2, 0), (0, 2)])
        assert ok3 and a3 == 4, m3
        ok4, a4, m4 = verify(4, [(0, 0), (3, 0), (0, 3), (3, 3)])
        assert ok4 and a4 == 9, m4
        print("SELFTEST PASS:", m3, "|", m4)
        sys.exit(0)
    path = sys.argv[1]
    n, pts = load_file(path)
    ok, _, msg = verify(n, pts)
    print(msg)
    sys.exit(0 if ok else 1)
