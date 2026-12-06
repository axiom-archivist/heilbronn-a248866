# Explicit Lower Bounds for the Discrete Heilbronn Triangle Problem (OEIS A248866)

Kernel-verified Lean 4 proofs and independent exact-integer verifiers establishing four explicit lower bounds for [OEIS A248866](https://oeis.org/A248866) beyond its March 2015 frontier (`n = 13`):

| `n` | Grid | Verified Bound | Min Area | Min-Area Multiplicity | Total Triples | Symmetry | Witness File |
| :---: | :---: | :---: | :---: | :---: | :---: | :---: | :--- |
| `14` | `{0..13}²` | **`a(14) ≥ 6`** | `3` | `12` | `364` | `C₂` (`\|Stab\| = 2`) | `witnesses/a248866_n14_t6.txt` |
| `16` | `{0..15}²` | **`a(16) ≥ 8`** | `4` | `8` | `560` | `C₄` (`\|Stab\| = 4`) | `witnesses/a248866_n16_t8.txt` |
| `20` | `{0..19}²` | **`a(20) ≥ 7`** | `3.5` | `40` | `1,140` | `D₄` (`\|Stab\| = 8`) | `witnesses/a248866_n20_t7.txt` |
| `32` | `{0..31}²` | **`a(32) ≥ 7`** | `3.5` | `56` | `4,960` | `C₄` (`\|Stab\| = 4`) | `witnesses/a248866_n32_t7.txt` |

## Problem Statement

For `n ≥ 3`, **OEIS A248866** defines `a(n)` as twice the maximum, over all `n`-element subsets `S ⊆ {0, …, n - 1}²`, of the smallest Euclidean area of a triangle formed by three distinct points of `S`:

$$a(n) = \max_{\substack{S \subseteq \{0,\dots,n-1\}^2 \\ |S| = n}} \;\min_{\substack{\{p,q,r\} \subseteq S \\ |\{p,q,r\}|=3}} \bigl|(q_x - p_x)(r_y - p_y) - (r_x - p_x)(q_y - p_y)\bigr|$$

The previously recorded exact values (Gordon Hamilton and Hiroaki Yamanouchi, March 2015) are:

`a(3..13) = 4, 9, 6, 6, 5, 6, 5, 6, 6, 6, 6`

accompanied by the OEIS comment: *"It is conjectured that the sequence has an infinite repetition of only two integers."*

### Scope and Precision

* **What is proved here:** `a(14) ≥ 6`, `a(16) ≥ 8`, `a(20) ≥ 7`, and `a(32) ≥ 7`. In particular, `a(16) ≥ 8`, `a(20) ≥ 7`, and `a(32) ≥ 7` **refute the narrow reading** that `a(n) ∈ {5, 6}` for all `n ≥ 5`. In addition, exhaustive search in `search/probe_sym_c4.cpp` shows that within `C₂` (180° rotational) symmetry, `a(14) ≤ 6` (`79,365` nodes) and `a(16) ≤ 8` (`225,382` nodes), and within `C₄` (90° rotational) symmetry, `a(20) ≤ 7` (`4,036` nodes), `a(32) ≤ 7` (`3,078,845` nodes), and no `C₄`-symmetric witness reaches `T ≥ 7` for `n = 24` (`54,951` nodes) or `n = 28` (`562,158` nodes).
* **What is *not* proved here:** Exact unrestricted equalities `a(n) = t` (asymmetric configurations could still achieve larger values), and the stronger asymptotic question of whether there exists some threshold `N₀` beyond which `a(n)` takes only two integer values.
* **Literature & primary-source check (December 2026):** All 11 published witnesses `a(3..13)` in Hiroaki Yamanouchi's official OEIS attachment (`a248866.txt`) were checked offline in an earlier session against this exact definition (`11/11` match), while the four verbatim OEIS `%e` examples (`a(3) = 4`, `a(6) = 6`, non-optimal `a(8) ≥ 4`, and `a(8) = 6`) are embedded directly inside `verifiers/verify_heron_shoelace.py`. Searches across OEIS, arXiv, MathOverflow, Mathematics Stack Exchange, and GitHub found no prior published witness beyond the March 2015 OEIS frontier (`n = 13`) establishing `a(14) ≥ 6`, `a(16) ≥ 8`, `a(20) ≥ 7`, or `a(32) ≥ 7` (while continuous Heilbronn bounds — Roth 1951, Komlós–Pintz–Szemerédi 1982, Beyleveld 2006, Cohen–Pohoata–Zakharov 2023, Sudermann-Merx 2026 — address the real unit square `[0, 1]²` rather than the integer lattice `{0, …, n - 1}²`). Accordingly, this repository claims only to extend the range of verified lower bounds reported in the cited OEIS entry and leaves priority outside those indexed sources open (unindexed private computations cannot be ruled out).

## Closed-Form Structure of the `n = 16` Witness

The `n = 16` witness achieving `min(2·Area) = 8` is a projected 4-dimensional binary cube (equivalently, four axis-aligned translates of a single tilted square of side `√26`):

$$S_{16} = (0, 1) + \{0, 1\}(5, -1) + \{0, 1\}(1, 5) + \{0, 1\}(9, 0) + \{0, 1\}(0, 9)$$

All coordinates belong to `{0, 1, 5, 6, 9, 10, 14, 15}`, each of the four boundary edges `x = 0`, `x = 15`, `y = 0`, `y = 15` contains exactly 2 points, and the smallest triangle twice-area histogram is `8 (×8), 9 (×36), 10 (×24), 17 (×20), 18 (×8), 19 (×16), …`.

Scaled to the unit square `[0, 1]²`, `S₁₆` achieves minimum triangle area `4/225 ≈ 0.01777778`, strictly below Mark Beyleveld's (2006) continuous `n = 16` lower bound `7/341 ≈ 0.02052786` (which scales to `3150/341 ≈ 9.24` on `{0..15}²`). Geometrically, Beyleveld's continuous witness is itself a `C₂`-symmetric projected 4-cube on the rectangular lattice `{0..31} × {0..33}`, `(0, 10) + {0, 1}(2, -10) + {0, 1}(8, 2) + {0, 1}(21, 0) + {0, 1}(0, 21)`. Naively rounding Beyleveld's coordinates onto `{0..15}²` collapses to `min(2·Area) = 0` due to collinear points, whereas `S₁₆` is a distinct `C₄`-symmetric square-lattice realization on `{0..15}²`.

## Quick Self-Contained Check (Zero Dependencies)

```python
import itertools
S16 = [
    (5*b1 + b2 + 9*b3, 1 - b1 + 5*b2 + 9*b4)
    for b1 in (0,1) for b2 in (0,1) for b3 in (0,1) for b4 in (0,1)
]
assert len(set(S16)) == 16 and all(0 <= x < 16 and 0 <= y < 16 for x, y in S16)
a2 = [abs((b[0]-a[0])*(c[1]-a[1]) - (c[0]-a[0])*(b[1]-a[1]))
      for a, b, c in itertools.combinations(S16, 3)]
print(min(a2), a2.count(min(a2)), len(a2))  # 8 8 560
```

## Full Reproducibility

### 1. Lean 4 Formal Proof (Zero Mathlib, Pure Kernel Reduction)

Requires `elan` / Lean `v4.35.0` (pinned in `lean-toolchain`). Uses zero external packages, zero `sorry` in `Solution.lean`, zero `native_decide` (`Lean.ofReduceBool`), and only Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.

```bash
lake build
```

**Proof architecture:** `Solution.lean` proves permutation invariance of `twiceArea` to reduce arbitrary distinct triples to strictly ordered `i < j < k`, cutting the check count sixfold. It then proves `valid_of_checks` so that `rfl` over `checkInBounds`, `checkDistinct`, and `checkTriples` certifies every witness directly inside Lean's kernel without `native_decide`.

The repository follows the [Palomar Registry](https://palomar-registry.org/how-to-submit) Comparator layout:

* `Challenge.lean` — minimal auditable statement module (intentional `sorry` holes).
* `Solution.lean` — complete proof module verified purely in Lean's kernel via reflection (`rfl` over strictly ordered pairs and triples).
* `comparator.json` — Comparator contract selecting the five theorems `HeilbronnA248866.lower_bound_14`, `HeilbronnA248866.lower_bound_16`, `HeilbronnA248866.lower_bound_20`, `HeilbronnA248866.lower_bound_32`, and `HeilbronnA248866.exceeds_six_above_13` (`definition_names: []`; `twiceArea` and `ValidGridConfig` are verified transitively through the theorem types, with `enable_nanoda: true`).
* `formalization.yaml` — `v0.4` structured provenance and AI-disclosure metadata.

### 2. Dual Independent Python Verifiers

```bash
python3 verifiers/verify_cross.py --selftest
python3 verifiers/verify_cross.py witnesses/a248866_n14_t6.txt
python3 verifiers/verify_cross.py witnesses/a248866_n16_t8.txt
python3 verifiers/verify_cross.py witnesses/a248866_n20_t7.txt
python3 verifiers/verify_cross.py witnesses/a248866_n32_t7.txt
python3 verifiers/verify_heron_shoelace.py
sha256sum -c witnesses/SHA256SUMS
```

`verifiers/verify_heron_shoelace.py` shares zero code with `verify_cross.py` and re-checks every triple using both the Shoelace formula and the exact integer Heron identity `16A² = 4a²b² - (a² + b² - c²)²`, performs a brute-force interior-lattice-point Pick's theorem check on all minimal triangles of `n = 16` (`8` triangles) and `n = 32` (`56` triangles), calibrates against all four verbatim OEIS `%e` examples (`a(3) = 4`, `a(6) = 6`, non-optimal `a(8) ≥ 4`, and `a(8) = 6`), and asserts every witness file's SHA-256 digest against `witnesses/SHA256SUMS`.

### 3. Re-running the C++17 Symmetry Search

```bash
g++ -O3 -march=native -std=c++17 search/probe_sym_c4.cpp -o probe_sym_c4
./probe_sym_c4
```

## AI-Assistance Disclosure & Credits

* **Prior work:** Problem formulation and exact terms `a(3..13)` are due to Gordon Hamilton and Hiroaki Yamanouchi ([OEIS A248866](https://oeis.org/A248866), March 2015). The `n = 16` continuous unit-square reference record (`7/341`) is due to Mark Beyleveld (2006), originally archived at Erich Friedman's Packing Center and compiled by Nathan Sudermann-Merx (`arXiv:2603.11107`, 2026).
* **Methodology & transparency:** I (Yassir Essai, `@axiom-archivist`) selected the target, checked all 11 witnesses in Yamanouchi's `a248866.txt` offline against the OEIS convention (`11/11` match), and audited every witness and theorem statement; **Gemini 4 (Antigravity)** assisted with writing the C++17 search code, standalone Python verifiers, Lean 4 formalization, and documentation. Every mathematical claim rests strictly on Lean 4's kernel and elementary exact integer arithmetic, not on AI output.

## License

MIT License (see `LICENSE`).
