module

public section

/-!
# Proved Solution for OEIS A248866 Lower Bounds

Self-contained, zero-Mathlib, pure-kernel proof of `lower_bound_14`,
`lower_bound_16`, `lower_bound_20`, `lower_bound_32`, and `exceeds_six_above_13`.

Every finite determinant check is executed by Lean's trusted kernel via
ordinary reflection (`rfl` on bounded loops over strictly ordered pairs
`i < j` and triples `i < j < k`). `native_decide` (`Lean.ofReduceBool`)
and `sorry` are never used.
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

private theorem twiceArea_swap23 (p q r : Int × Int) :
    twiceArea p r q = twiceArea p q r := by
  unfold twiceArea
  have h : (r.1 - p.1) * (q.2 - p.2) - (q.1 - p.1) * (r.2 - p.2) =
      -((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)) := by
    rw [Int.neg_sub]
  rw [h, Int.natAbs_neg]

private theorem twiceArea_swap12 (p q r : Int × Int) :
    twiceArea q p r = twiceArea p q r := by
  unfold twiceArea
  have h : (p.1 - q.1) * (r.2 - q.2) - (r.1 - q.1) * (p.2 - q.2) =
      -((q.1 - p.1) * (r.2 - p.2) - (r.1 - p.1) * (q.2 - p.2)) := by
    grind
  rw [h, Int.natAbs_neg]

private theorem twiceArea_ge_of_ordered {n t : Nat} (f : Fin n → Fin n × Fin n)
    (hord : ∀ i j k : Fin n, i.val < j.val → j.val < k.val →
      twiceArea (Int.ofNat (f i).1.val, Int.ofNat (f i).2.val)
                (Int.ofNat (f j).1.val, Int.ofNat (f j).2.val)
                (Int.ofNat (f k).1.val, Int.ofNat (f k).2.val) ≥ t) :
    ∀ i j k : Fin n, i ≠ j → j ≠ k → i ≠ k →
      twiceArea (Int.ofNat (f i).1.val, Int.ofNat (f i).2.val)
                (Int.ofNat (f j).1.val, Int.ofNat (f j).2.val)
                (Int.ofNat (f k).1.val, Int.ofNat (f k).2.val) ≥ t := by
  intro i j k hij hjk hik
  have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
  have hjk' : j.val ≠ k.val := fun h => hjk (Fin.ext h)
  have hik' : i.val ≠ k.val := fun h => hik (Fin.ext h)
  by_cases h1 : i.val < j.val
  · by_cases h2 : j.val < k.val
    · exact hord i j k h1 h2
    · have hkj : k.val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hjk')
      by_cases h3 : i.val < k.val
      · rw [← twiceArea_swap23]; exact hord i k j h3 hkj
      · have hki : k.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3) (Ne.symm hik')
        rw [← twiceArea_swap23, ← twiceArea_swap12]; exact hord k i j hki h1
  · have hji : j.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h1) (Ne.symm hij')
    by_cases h2 : i.val < k.val
    · rw [← twiceArea_swap12]; exact hord j i k hji h2
    · have hki : k.val < i.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h2) (Ne.symm hik')
      by_cases h3 : j.val < k.val
      · rw [← twiceArea_swap12, ← twiceArea_swap23]; exact hord j k i h3 hki
      · have hkj : k.val < j.val := Nat.lt_of_le_of_ne (Nat.le_of_not_lt h3) (Ne.symm hjk')
        rw [← twiceArea_swap12, ← twiceArea_swap23, ← twiceArea_swap12]
        exact hord k j i hkj hji

private def checkForallLt (bound : Nat) (p : Nat → Bool) : Bool :=
  match bound with
  | 0 => true
  | m + 1 => p m && checkForallLt m p

private theorem checkForallLt_sound (bound : Nat) (p : Nat → Bool)
    (h : checkForallLt bound p = true) : ∀ i, i < bound → p i = true := by
  induction bound with
  | zero => intro i hi; exact False.elim (Nat.not_lt_zero i hi)
  | succ m ih =>
    simp only [checkForallLt, Bool.and_eq_true] at h
    intro i hi
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hlt | heq
    · exact ih h.2 i hlt
    · subst heq; exact h.1

private def ptAt (pts : Array (Nat × Nat)) (i : Nat) : Int × Int :=
  let q := pts.getD i (0, 0)
  (Int.ofNat q.1, Int.ofNat q.2)

private def checkInBounds (pts : Array (Nat × Nat)) (n : Nat) : Bool :=
  (pts.size == n) &&
  checkForallLt n fun i =>
    let q := pts.getD i (0, 0)
    decide (q.1 < n) && decide (q.2 < n)

private def checkDistinct (pts : Array (Nat × Nat)) (n : Nat) : Bool :=
  checkForallLt n fun j =>
    checkForallLt j fun i =>
      decide (pts.getD i (0, 0) != pts.getD j (0, 0))

private def checkTriples (pts : Array (Nat × Nat)) (n t : Nat) : Bool :=
  checkForallLt n fun k =>
    checkForallLt k fun j =>
      checkForallLt j fun i =>
        decide (twiceArea (ptAt pts i) (ptAt pts j) (ptAt pts k) ≥ t)

private theorem valid_of_checks (pts : Array (Nat × Nat)) (n t : Nat)
    (hb : checkInBounds pts n = true)
    (hd : checkDistinct pts n = true)
    (ht : checkTriples pts n t = true) :
    ∃ f : Fin n → Fin n × Fin n, ValidGridConfig n f t := by
  simp only [checkInBounds, Bool.and_eq_true, beq_iff_eq] at hb
  have hxy : ∀ i, i < n → (pts.getD i (0, 0)).1 < n ∧ (pts.getD i (0, 0)).2 < n := by
    intro i hi
    have h := checkForallLt_sound n _ hb.2 i hi
    simp only [Bool.and_eq_true, decide_eq_true_eq] at h
    exact h
  let f : Fin n → Fin n × Fin n := fun i =>
    (⟨(pts.getD i.val (0, 0)).1, (hxy i.val i.isLt).1⟩,
     ⟨(pts.getD i.val (0, 0)).2, (hxy i.val i.isLt).2⟩)
  refine ⟨f, ?_, ?_⟩
  · intro i j hij heq
    have hpair : pts.getD i.val (0, 0) = pts.getD j.val (0, 0) := by
      have h1 : (f i).1.val = (f j).1.val := congrArg (fun p => p.1.val) heq
      have h2 : (f i).2.val = (f j).2.val := congrArg (fun p => p.2.val) heq
      exact Prod.ext h1 h2
    have hne : ∀ a b, a < b → b < n → pts.getD a (0, 0) ≠ pts.getD b (0, 0) := by
      intro a b hab hbn
      have h1 := checkForallLt_sound n _ hd b hbn
      have h2 := checkForallLt_sound b _ h1 a hab
      simp only [decide_eq_true_eq, bne_iff_ne] at h2
      exact h2
    have hij' : i.val ≠ j.val := fun h => hij (Fin.ext h)
    rcases Nat.lt_or_gt_of_ne hij' with hlt | hgt
    · exact hne i.val j.val hlt j.isLt hpair
    · exact hne j.val i.val hgt i.isLt hpair.symm
  · apply twiceArea_ge_of_ordered f
    intro i j k hij hjk
    have h1 := checkForallLt_sound n _ ht k k.isLt
    have h2 := checkForallLt_sound k.val _ h1 j.val hjk
    have h3 := checkForallLt_sound j.val _ h2 i.val hij
    simp only [decide_eq_true_eq] at h3
    exact h3

/-- Centrally symmetric (`C₂`) 14-point witness in `{0, …, 13}²` with `min(2·Area) = 6`. -/
private def witness14 : Array (Nat × Nat) := #[
  (0, 0), (13, 13), (0, 7), (13, 6),
  (1, 5), (12, 8), (1, 12), (12, 1),
  (4, 13), (9, 0), (6, 1), (7, 12),
  (6, 9), (7, 4)
]

/-- 4-fold rotationally symmetric (`C₄`) 16-point witness in `{0, …, 15}²` with
`min(2·Area) = 8`, equal to the projected 4-cube
`(0, 1) + {0, 1}(5, -1) + {0, 1}(1, 5) + {0, 1}(9, 0) + {0, 1}(0, 9)`. -/
private def witness16 : Array (Nat × Nat) := #[
  (0, 1), (15, 14), (0, 10), (15, 5),
  (1, 6), (14, 9), (1, 15), (14, 0),
  (5, 0), (10, 15), (5, 9), (10, 6),
  (6, 5), (9, 10), (6, 14), (9, 1)
]

/-- Dihedrally symmetric (`D₄`) 20-point witness in `{0, …, 19}²` with `min(2·Area) = 7`. -/
private def witness20 : Array (Nat × Nat) := #[
  (0, 0), (19, 0), (19, 19), (0, 19),
  (1, 5), (14, 1), (18, 14), (5, 18),
  (4, 6), (13, 4), (15, 13), (6, 15),
  (5, 1), (18, 5), (14, 18), (1, 14),
  (6, 4), (15, 6), (13, 15), (4, 13)
]

/-- 4-fold rotationally symmetric (`C₄`) 32-point witness in `{0, …, 31}²` with
`min(2·Area) = 7`. -/
private def witness32 : Array (Nat × Nat) := #[
  (0, 6), (25, 0), (31, 25), (6, 31),
  (0, 13), (18, 0), (31, 18), (13, 31),
  (1, 2), (29, 1), (30, 29), (2, 30),
  (3, 1), (30, 3), (28, 30), (1, 28),
  (3, 10), (21, 3), (28, 21), (10, 28),
  (4, 6), (25, 4), (27, 25), (6, 27),
  (8, 2), (29, 8), (23, 29), (2, 23),
  (12, 12), (19, 12), (19, 19), (12, 19)
]

/-- OEIS A248866 lower bound `a(14) ≥ 6` (minimum triangle area `3`). -/
theorem lower_bound_14 :
    ∃ f : Fin 14 → Fin 14 × Fin 14, ValidGridConfig 14 f 6 :=
  valid_of_checks witness14 14 6 rfl rfl rfl

/-- OEIS A248866 lower bound `a(16) ≥ 8` (minimum triangle area `4`). -/
theorem lower_bound_16 :
    ∃ f : Fin 16 → Fin 16 × Fin 16, ValidGridConfig 16 f 8 :=
  valid_of_checks witness16 16 8 rfl rfl rfl

/-- OEIS A248866 lower bound `a(20) ≥ 7` (minimum triangle area `7/2`). -/
theorem lower_bound_20 :
    ∃ f : Fin 20 → Fin 20 × Fin 20, ValidGridConfig 20 f 7 :=
  valid_of_checks witness20 20 7 rfl rfl rfl

/-- OEIS A248866 lower bound `a(32) ≥ 7` (minimum triangle area `7/2`). -/
theorem lower_bound_32 :
    ∃ f : Fin 32 → Fin 32 × Fin 32, ValidGridConfig 32 f 7 :=
  valid_of_checks witness32 32 7 rfl rfl rfl

/-- Explicit refutation of the narrow conjecture that `a(n) ∈ {5, 6}` for all
`n ≥ 5`: there exists `n ≥ 14` with an `n`-point subset of `{0, …, n - 1}²`
whose every triangle has twice-area at least `7`. -/
theorem exceeds_six_above_13 :
    ∃ n : Nat, n ≥ 14 ∧ ∃ f : Fin n → Fin n × Fin n, ValidGridConfig n f 7 := by
  rcases lower_bound_16 with ⟨f, hdist, harea⟩
  refine ⟨16, by decide, f, hdist, fun i j k hij hjk hik => ?_⟩
  exact Nat.le_trans (by decide : 7 ≤ 8) (harea i j k hij hjk hik)

end HeilbronnA248866
