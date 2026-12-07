import Mathlib.Tactic.Ring

/-!
Adjacent-difference factor from Gabizon–Williamson Plookup and PlonKup.

`plookupFactor β γ x_curr x_next = γ * (1 + β) + x_curr + β * x_next`
is the linear form whose product, along a sorted multiset, cancels every
lookup hit. A repeated entry (a hit) factors as `(1 + β) * (γ + x)`.
Two distinct challenges `β` separate the ordered step `(x_curr, x_next)`.
-/

namespace VerifiedPlonKup.SortedDifferenceBivariate

variable {R : Type*} [CommRing R]

/-- Plookup / PlonKup factor on one sorted adjacent pair. -/
def plookupFactor (β γ x_curr x_next : R) : R :=
  γ * (1 + β) + x_curr + β * x_next

/-- Affine shape: intercept `γ + x_curr`, slope `γ + x_next`. -/
lemma plookupFactor_affine (β γ x_curr x_next : R) :
    plookupFactor β γ x_curr x_next = (γ + x_curr) + β * (γ + x_next) := by
  simp only [plookupFactor]; ring

/-- A lookup hit is a stutter: `x_next = x_curr` pulls out `(1 + β)`. -/
theorem stutter_repeat_reduces_to_query_factor (β γ x_curr : R) :
    plookupFactor β γ x_curr x_curr = (1 + β) * (γ + x_curr) := by
  simp only [plookupFactor]; ring

/-- The table step `(t0, t1)` is the only non-hit factor on a one-query sort. -/
theorem three_element_one_query_product_match (β γ t0 t1 : R) :
    plookupFactor β γ t0 t0 * plookupFactor β γ t0 t1 =
      ((1 + β) * (γ + t0)) * plookupFactor β γ t0 t1 := by
  rw [stutter_repeat_reduces_to_query_factor]

/-- Two hits, on `t0` and on `t1`, leave only the table step `(t0, t1)`. -/
theorem four_element_two_queries_product_match (β γ t0 t1 : R) :
    plookupFactor β γ t0 t0 * plookupFactor β γ t0 t1 * plookupFactor β γ t1 t1 =
      ((1 + β) ^ 2 * (γ + t1) * (γ + t0)) * plookupFactor β γ t0 t1 := by
  simp only [plookupFactor]; ring

/-- Difference of two challenges scales exactly the next-wire gap. -/
lemma challenge_gap_scales_next
    (β1 β2 γ u1 v1 u2 v2 : R)
    (h1 : plookupFactor β1 γ u1 v1 = plookupFactor β1 γ u2 v2)
    (h2 : plookupFactor β2 γ u1 v1 = plookupFactor β2 γ u2 v2) :
    (β1 - β2) * (v1 - v2) = 0 := by
  have d1 : plookupFactor β1 γ u1 v1 - plookupFactor β1 γ u2 v2 = 0 := sub_eq_zero.mpr h1
  have d2 : plookupFactor β2 γ u1 v1 - plookupFactor β2 γ u2 v2 = 0 := sub_eq_zero.mpr h2
  have h :
      (β1 - β2) * (v1 - v2) =
        (plookupFactor β1 γ u1 v1 - plookupFactor β1 γ u2 v2) -
          (plookupFactor β2 γ u1 v1 - plookupFactor β2 γ u2 v2) := by
    simp only [plookupFactor]; ring
  rw [h, d1, d2, sub_self]

/-- Once the next wires agree, the current wires agree at either challenge. -/
lemma current_eq_of_next_eq
    (β γ u1 v1 u2 v2 : R)
    (h : plookupFactor β γ u1 v1 = plookupFactor β γ u2 v2)
    (hv : v1 = v2) : u1 = u2 := by
  have d : plookupFactor β γ u1 v1 - plookupFactor β γ u2 v2 = 0 := sub_eq_zero.mpr h
  have hdiff : u1 - u2 = plookupFactor β γ u1 v1 - plookupFactor β γ u2 v2 := by
    simp only [plookupFactor, hv]; ring
  exact sub_eq_zero.mp (hdiff.trans d)

/-- Two challenges with unit gap bind the ordered pair `(x_curr, x_next)`. -/
theorem distinct_step_captures_ordered_pair
    (β1 β2 γ u1 v1 u2 v2 inv : R)
    (h1 : plookupFactor β1 γ u1 v1 = plookupFactor β1 γ u2 v2)
    (h2 : plookupFactor β2 γ u1 v1 = plookupFactor β2 γ u2 v2)
    (hinv : (β1 - β2) * inv = 1) :
    u1 = u2 ∧ v1 = v2 := by
  have hgap : (β1 - β2) * (v1 - v2) = 0 := challenge_gap_scales_next β1 β2 γ u1 v1 u2 v2 h1 h2
  have hv0 : v1 - v2 = 0 := by
    calc
      v1 - v2 = (1 : R) * (v1 - v2) := by rw [one_mul]
      _ = ((β1 - β2) * inv) * (v1 - v2) := by rw [hinv]
      _ = inv * ((β1 - β2) * (v1 - v2)) := by ring
      _ = inv * 0 := by rw [hgap]
      _ = 0 := by rw [mul_zero]
  have hv : v1 = v2 := sub_eq_zero.mp hv0
  exact ⟨current_eq_of_next_eq β1 γ u1 v1 u2 v2 h1 hv, hv⟩

/-- A single stutter contributes one query factor, independent of the step. -/
theorem stutter_cancels_in_sorted_prefix (β γ x y : R) :
    plookupFactor β γ x x * plookupFactor β γ x y =
      (1 + β) * (γ + x) * plookupFactor β γ x y := by
  rw [stutter_repeat_reduces_to_query_factor, mul_assoc]

end VerifiedPlonKup.SortedDifferenceBivariate
