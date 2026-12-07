import Mathlib.Algebra.Group.Basic
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

/-!
Merged grand-product accumulator from PlonKup (Gabizon, Williamson, Ciobotaru).

A single running product `Z` folds the permutation numerator/denominator with the
lookup numerator/denominator. Checking only `Π_perm · Π_lookup = 1` lets two
broken factors cancel. A linear batch in two independent challenges `δ1`, `δ2`
separates them, and the cyclic boundary `Z_0 = 1` telescopes the row ratios.
-/

namespace VerifiedPlonKup.UnifiedGrandProduct

variable {R : Type*} [CommRing R]

/-- Numerator of one merged accumulator step: permutation factor times lookup factor. -/
def mergedStep (nPerm nLook : R) : R := nPerm * nLook

/-- Two separate commitments `(Z_perm, Z_lookup)` versus one unified `Z`. -/
def separateCommitmentCount : Nat := 1 + 1

def unifiedCommitmentCount : Nat := 1

/-- Right inverse cancels a left factor. -/
lemma cancel_left_of_right_inv {u inv x y : R} (hinv : u * inv = 1)
    (h : u * x = u * y) : x = y := by
  have hcomm : inv * u = 1 := by rw [mul_comm, hinv]
  calc
    x = (1 : R) * x := by rw [one_mul]
    _ = (inv * u) * x := by rw [hcomm]
    _ = inv * (u * x) := by rw [mul_assoc]
    _ = inv * (u * y) := by rw [h]
    _ = (inv * u) * y := by rw [← mul_assoc]
    _ = (1 : R) * y := by rw [hcomm]
    _ = y := by rw [one_mul]

/-- `(-1) * (-1) = 1` while each factor differs from `1`. -/
theorem unseparated_product_merge_cancellation_attack :
    ∃ P_perm P_look : ℤ, P_perm ≠ 1 ∧ P_look ≠ 1 ∧ P_perm * P_look = 1 := by
  refine ⟨-1, -1, ?_, ?_, ?_⟩
  · decide
  · decide
  · decide

/-- Two independent batches force both grand products back to `1`. -/
theorem delta_linear_batch_prevents_cancellation
    (P_perm P_look δ1 δ2 inv : R)
    (h1 : (P_perm - 1) + δ1 * (P_look - 1) = 0)
    (h2 : (P_perm - 1) + δ2 * (P_look - 1) = 0)
    (hinv : (δ1 - δ2) * inv = 1) :
    P_perm = 1 ∧ P_look = 1 := by
  have hdiff : (δ1 - δ2) * (P_look - 1) = 0 := by
    have hstep : (δ1 - δ2) * (P_look - 1) =
        ((P_perm - 1) + δ1 * (P_look - 1)) -
          ((P_perm - 1) + δ2 * (P_look - 1)) := by ring
    rw [hstep, h1, h2, sub_self]
  have hlook0 : P_look - 1 = 0 := by
    have hscaled : (δ1 - δ2) * (P_look - 1) = (δ1 - δ2) * 0 := by
      rw [hdiff, mul_zero]
    exact cancel_left_of_right_inv hinv hscaled
  have hlook : P_look = 1 := sub_eq_zero.mp hlook0
  have hperm0 : P_perm - 1 = 0 := by
    have hrewrite : (P_perm - 1) + δ1 * (P_look - 1) = P_perm - 1 := by
      rw [hlook0, mul_zero, add_zero]
    rw [← hrewrite, h1]
  exact ⟨sub_eq_zero.mp hperm0, hlook⟩

/-- Three cyclic rows with `Z0 = 1` and an invertible interior product telescope. -/
theorem cyclic_three_row_accumulator_telescope
    (Z0 Z1 Z2 d0 d1 d2 n0 n1 n2 inv : R)
    (hZ0 : Z0 = 1)
    (h01 : Z1 * d0 = Z0 * n0)
    (h12 : Z2 * d1 = Z1 * n1)
    (h20 : Z0 * d2 = Z2 * n2)
    (hinv : (Z1 * Z2) * inv = 1) :
    d0 * d1 * d2 = n0 * n1 * n2 := by
  have hprod :
      (Z1 * d0) * (Z2 * d1) * (Z0 * d2) =
        (Z0 * n0) * (Z1 * n1) * (Z2 * n2) := by
    rw [h01, h12, h20]
  have hL :
      (Z1 * d0) * (Z2 * d1) * (Z0 * d2) =
        (Z0 * (Z1 * Z2)) * (d0 * d1 * d2) := by ring
  have hR :
      (Z0 * n0) * (Z1 * n1) * (Z2 * n2) =
        (Z0 * (Z1 * Z2)) * (n0 * n1 * n2) := by ring
  have hcancel :
      (Z0 * (Z1 * Z2)) * (d0 * d1 * d2) =
        (Z0 * (Z1 * Z2)) * (n0 * n1 * n2) := by
    rw [← hL, hprod, hR]
  have hunit : Z0 * (Z1 * Z2) = Z1 * Z2 := by
    rw [hZ0, one_mul]
  have hface :
      (Z1 * Z2) * (d0 * d1 * d2) = (Z1 * Z2) * (n0 * n1 * n2) := by
    rw [← hunit, hcancel, hunit]
  exact cancel_left_of_right_inv hinv hface

/-- One unified accumulator polynomial replaces the pair `(Z_perm, Z_lookup)`. -/
theorem merged_accumulator_saves_one_commitment :
    unifiedCommitmentCount < separateCommitmentCount := by
  simp only [unifiedCommitmentCount, separateCommitmentCount]
  decide

end VerifiedPlonKup.UnifiedGrandProduct
