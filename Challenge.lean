module

public section

/-!
# Discrete Heilbronn Triangle Problem Lower Bounds (OEIS A248866)

Advertised statement surface for Palomar Registry Comparator verification.

For an integer `n ≥ 3`, OEIS A248866 defines `a(n)` as twice the maximum,
over all `n`-element subsets `S ⊆ {0, …, n - 1}²`, of the minimum Euclidean
area of a triangle formed by three distinct points of `S`. Every lattice
triangle has half-integer area, so twice the area equals the absolute value
of the exact 2×2 integer determinant `twiceArea`.

Known exact terms on OEIS A248866 (frozen since March 2015) are:
`a(3..13) = 4, 9, 6, 6, 5, 6, 5, 6, 6, 6, 6`
(Gordon Hamilton and Hiroaki Yamanouchi, 2015), accompanied by the comment:
*"It is conjectured that the sequence has an infinite repetition of only two integers."*

This module advertises five existence lower bounds:
- `lower_bound_14`: `a(14) ≥ 6` (minimum triangle area `3`).
- `lower_bound_16`: `a(16) ≥ 8` (minimum triangle area `4`), realized by the
  4-fold rotationally symmetric (`C₄`) projected 4-cube
  `S₁₆ = (0, 1) + {0, 1}(5, -1) + {0, 1}(1, 5) + {0, 1}(9, 0) + {0, 1}(0, 9)`.
- `lower_bound_20`: `a(20) ≥ 7` (minimum triangle area `7/2`), realized by a
  dihedrally symmetric (`D₄`) 20-point configuration.
- `lower_bound_32`: `a(32) ≥ 7` (minimum triangle area `7/2`), realized by a
  4-fold rotationally symmetric (`C₄`) 32-point configuration.
- `exceeds_six_above_13`: explicit refutation of the narrow reading
  `a(n) ∈ {5, 6}` for all `n ≥ 5`.

Scope caveat: these theorems prove lower bounds (`a(n) ≥ t`), not exact
equalities (`a(n) = t`), and do not resolve the stronger asymptotic question
of whether some threshold `N₀` exists beyond which `a(n)` takes only two values.

All `sorry` occurrences in this file are intentional statement-only holes
matched against the completely `sorry`-free, zero-Mathlib `Solution.lean`.
-/

namespace HeilbronnA248866

/-- Twice the Euclidean area of the lattice triangle with integer vertices
`p`, `q`, `r`, computed exactly as
`|(q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)|`. -/
@[expose] def twiceArea (p q r : Int × Int) : Nat :=
  ((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)).natAbs

/-- A map `f : Fin n → Fin n × Fin n` is a valid discrete Heilbronn witness at
twice-area threshold `t` if its `n` points in `{0, …, n - 1}²` are pairwise
distinct and every triple of distinct points forms a triangle of twice-area
at least `t`. -/
@[expose] def ValidGridConfig (n : Nat) (f : Fin n → Fin n × Fin n) (t : Nat) : Prop :=
  (∀ i j : Fin n, i ≠ j → f i ≠ f j) ∧
  (∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
    twiceArea (Int.ofNat (f i).1.val, Int.ofNat (f i).2.val)
              (Int.ofNat (f j).1.val, Int.ofNat (f j).2.val)
              (Int.ofNat (f k).1.val, Int.ofNat (f k).2.val) ≥ t)

/-- OEIS A248866 lower bound `a(14) ≥ 6` (minimum triangle area `3`). -/
theorem lower_bound_14 :
    ∃ f : Fin 14 → Fin 14 × Fin 14, ValidGridConfig 14 f 6 := by
  sorry

/-- OEIS A248866 lower bound `a(16) ≥ 8` (minimum triangle area `4`). -/
theorem lower_bound_16 :
    ∃ f : Fin 16 → Fin 16 × Fin 16, ValidGridConfig 16 f 8 := by
  sorry

/-- OEIS A248866 lower bound `a(20) ≥ 7` (minimum triangle area `7/2`). -/
theorem lower_bound_20 :
    ∃ f : Fin 20 → Fin 20 × Fin 20, ValidGridConfig 20 f 7 := by
  sorry

/-- OEIS A248866 lower bound `a(32) ≥ 7` (minimum triangle area `7/2`). -/
theorem lower_bound_32 :
    ∃ f : Fin 32 → Fin 32 × Fin 32, ValidGridConfig 32 f 7 := by
  sorry

/-- Explicit refutation of the narrow conjecture that `a(n) ∈ {5, 6}` for all
`n ≥ 5`: there exists `n ≥ 14` with an `n`-point subset of `{0, …, n - 1}²`
whose every triangle has twice-area at least `7`. -/
theorem exceeds_six_above_13 :
    ∃ n : Nat, n ≥ 14 ∧ ∃ f : Fin n → Fin n × Fin n, ValidGridConfig n f 7 := by
  sorry

end HeilbronnA248866
