import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Finset.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Dummy-clamped 3-wire lookup compression from PlonKup
(Pearson et al., ePrint 2022/086). An active row emits `a + ζ b + ζ² c`.
An inactive arithmetic row clamps the query to a fixed table element `t_dummy`.
-/

namespace VerifiedPlonKup.LookupGateCompression

variable {R : Type*} [CommRing R]

/-- Boolean `q_K` selects the packed wire triple or clamps the query to `t_dummy`. -/
def compressedQuery (q_K ζ a b c t_dummy : R) : R :=
  q_K * (a + ζ * b + ζ ^ 2 * c) + (1 - q_K) * t_dummy

/-- Naive gating `q_K * v` sends every inactive row to zero. -/
def naiveQuery (q_K v : R) : R := q_K * v

/-- A unit factor cancels on the left of a zero product. -/
lemma eq_zero_of_isUnit_mul {u x : R} (hu : IsUnit u) (hx : u * x = 0) : x = 0 := by
  rcases hu with ⟨v, rfl⟩
  calc
    x = (1 : R) * x := by rw [one_mul]
    _ = (↑(v⁻¹) * (v : R)) * x := by rw [Units.inv_mul]
    _ = ↑(v⁻¹) * ((v : R) * x) := by rw [mul_assoc]
    _ = ↑(v⁻¹) * 0 := by rw [hx]
    _ = 0 := by rw [mul_zero]

theorem active_lookup_row_selects_triple (ζ a b c t_dummy : R) :
    compressedQuery 1 ζ a b c t_dummy = a + ζ * b + ζ ^ 2 * c := by
  simp only [compressedQuery]; ring

theorem inactive_arithmetic_row_clamps_to_dummy (ζ a b c t_dummy : R) :
    compressedQuery 0 ζ a b c t_dummy = t_dummy := by
  simp only [compressedQuery]; ring

theorem inactive_row_query_in_table (T : Finset R) (ζ a b c t_dummy : R) (ht : t_dummy ∈ T) :
    compressedQuery 0 ζ a b c t_dummy ∈ T := by
  rw [inactive_arithmetic_row_clamps_to_dummy]; exact ht

/-- Table `{5, 10}` excludes `0`, so `naiveQuery 0 99` cannot be a lookup hit,
while `compressedQuery` with dummy `5` stays inside the table. -/
theorem naive_unclamped_zero_outside_table_obstruction (ζ a b c : ℤ) :
    naiveQuery 0 (99 : ℤ) = 0 ∧ 0 ∉ ({5, 10} : Finset ℤ) ∧
      compressedQuery 0 ζ a b c (5 : ℤ) = 5 ∧ (5 : ℤ) ∈ ({5, 10} : Finset ℤ) := by
  refine ⟨by simp [naiveQuery], by decide, ?_, by decide⟩
  exact inactive_arithmetic_row_clamps_to_dummy ζ a b c 5

/-- Evaluations at three abscissae with pairwise unit differences separate the triple. -/
theorem three_zeta_separates_triple (ζ0 ζ1 ζ2 a1 b1 c1 a2 b2 c2 : R)
    (h10 : IsUnit (ζ1 - ζ0)) (h20 : IsUnit (ζ2 - ζ0)) (h12 : IsUnit (ζ1 - ζ2))
    (e0 : a1 + ζ0 * b1 + ζ0 ^ 2 * c1 = a2 + ζ0 * b2 + ζ0 ^ 2 * c2)
    (e1 : a1 + ζ1 * b1 + ζ1 ^ 2 * c1 = a2 + ζ1 * b2 + ζ1 ^ 2 * c2)
    (e2 : a1 + ζ2 * b1 + ζ2 ^ 2 * c1 = a2 + ζ2 * b2 + ζ2 ^ 2 * c2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have d0 : a1 + ζ0 * b1 + ζ0 ^ 2 * c1 - (a2 + ζ0 * b2 + ζ0 ^ 2 * c2) = 0 := sub_eq_zero.mpr e0
  have d1 : a1 + ζ1 * b1 + ζ1 ^ 2 * c1 - (a2 + ζ1 * b2 + ζ1 ^ 2 * c2) = 0 := sub_eq_zero.mpr e1
  have d2 : a1 + ζ2 * b1 + ζ2 ^ 2 * c1 - (a2 + ζ2 * b2 + ζ2 ^ 2 * c2) = 0 := sub_eq_zero.mpr e2
  have h10mul : (ζ1 - ζ0) * ((b1 - b2) + (ζ0 + ζ1) * (c1 - c2)) = 0 := by
    have h : (ζ1 - ζ0) * ((b1 - b2) + (ζ0 + ζ1) * (c1 - c2)) =
        (a1 + ζ1 * b1 + ζ1 ^ 2 * c1 - (a2 + ζ1 * b2 + ζ1 ^ 2 * c2)) -
          (a1 + ζ0 * b1 + ζ0 ^ 2 * c1 - (a2 + ζ0 * b2 + ζ0 ^ 2 * c2)) := by ring
    rw [h, d1, d0, sub_self]
  have h20mul : (ζ2 - ζ0) * ((b1 - b2) + (ζ0 + ζ2) * (c1 - c2)) = 0 := by
    have h : (ζ2 - ζ0) * ((b1 - b2) + (ζ0 + ζ2) * (c1 - c2)) =
        (a1 + ζ2 * b1 + ζ2 ^ 2 * c1 - (a2 + ζ2 * b2 + ζ2 ^ 2 * c2)) -
          (a1 + ζ0 * b1 + ζ0 ^ 2 * c1 - (a2 + ζ0 * b2 + ζ0 ^ 2 * c2)) := by ring
    rw [h, d2, d0, sub_self]
  have hdb1 : (b1 - b2) + (ζ0 + ζ1) * (c1 - c2) = 0 := eq_zero_of_isUnit_mul h10 h10mul
  have hdb2 : (b1 - b2) + (ζ0 + ζ2) * (c1 - c2) = 0 := eq_zero_of_isUnit_mul h20 h20mul
  have hdc : c1 - c2 = 0 := by
    apply eq_zero_of_isUnit_mul h12
    have h : (ζ1 - ζ2) * (c1 - c2) =
        ((b1 - b2) + (ζ0 + ζ1) * (c1 - c2)) - ((b1 - b2) + (ζ0 + ζ2) * (c1 - c2)) := by ring
    rw [h, hdb1, hdb2, sub_self]
  have hdb : b1 - b2 = 0 := by
    have h : b1 - b2 =
        ((b1 - b2) + (ζ0 + ζ1) * (c1 - c2)) - (ζ0 + ζ1) * (c1 - c2) := by ring
    rw [h, hdb1, hdc, mul_zero, sub_zero]
  have hda : a1 - a2 = 0 := by
    have h : a1 - a2 = (a1 + ζ0 * b1 + ζ0 ^ 2 * c1 - (a2 + ζ0 * b2 + ζ0 ^ 2 * c2)) -
        ζ0 * (b1 - b2) - ζ0 ^ 2 * (c1 - c2) := by ring
    rw [h, d0, hdb, hdc, mul_zero, mul_zero, sub_zero, sub_zero]
  exact ⟨sub_eq_zero.mp hda, sub_eq_zero.mp hdb, sub_eq_zero.mp hdc⟩

end VerifiedPlonKup.LookupGateCompression
