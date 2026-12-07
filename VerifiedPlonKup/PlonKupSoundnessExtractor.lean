import Mathlib.Algebra.Group.Basic
import Mathlib.Algebra.Ring.Prod
import Mathlib.Tactic.Ring

/-!
Quotient-opening batch extractors for PlonKup (Pearson et al., ePrint 2022/086).

A lookup factor `(γ + f)` is a pole of the grand product when it vanishes.
Two distinct challenges cannot both sit on that pole, and three challenges
with unit gaps extract the quadratic gate wires. On `ℤ × ℤ` a zero-divisor
blocks the same cancellation.
-/

namespace VerifiedPlonKup.PlonKupSoundnessExtractor

variable {R : Type*} [CommRing R]

/-- A unit factor cancels on the left of a zero product. -/
lemma eq_zero_of_isUnit_mul {u x : R} (hu : IsUnit u) (hx : u * x = 0) : x = 0 := by
  rcases hu with ⟨v, rfl⟩
  calc
    x = (1 : R) * x := by rw [one_mul]
    _ = (↑(v⁻¹) * (v : R)) * x := by rw [Units.inv_mul]
    _ = ↑(v⁻¹) * ((v : R) * x) := by rw [mul_assoc]
    _ = ↑(v⁻¹) * 0 := by rw [hx]
    _ = 0 := by rw [mul_zero]

/-- If `γ = -f_bad`, the lookup factor is zero and kills every batched product,
including the factor that would have been paired with a denominator. -/
theorem gamma_pole_annihilates_lookup_product_counterexample
    (β γ f_bad anything den : ℤ) (h : γ + f_bad = 0) :
    (1 + β) * (γ + f_bad) * anything = 0 ∧ (γ + f_bad) * den = 0 := by
  constructor
  · rw [h, mul_zero, zero_mul]
  · rw [h, zero_mul]

/-- Two challenges cannot both cancel the same table wire while their
difference stays invertible. -/
theorem plonkup_two_gamma_blocks_pole [Nontrivial R] (γ1 γ2 f inv : R)
    (h1 : γ1 + f = 0) (h2 : γ2 + f = 0) (hinv : (γ1 - γ2) * inv = 1) : False := by
  have hγ : γ1 = γ2 := add_right_cancel (by rw [h1, h2] : γ1 + f = γ2 + f)
  have h0 : (γ1 - γ2) * inv = 0 := by rw [hγ, sub_self, zero_mul]
  exact one_ne_zero (hinv.symm.trans h0)

/-- Openings of a quadratic at three challenges with pairwise unit gaps
extract the three gate coefficients. -/
theorem plonkup_three_challenge_gate_extract
    (γ0 γ1 γ2 a1 b1 c1 a2 b2 c2 : R)
    (h10 : IsUnit (γ1 - γ0)) (h20 : IsUnit (γ2 - γ0)) (h12 : IsUnit (γ1 - γ2))
    (e0 : a1 + γ0 * b1 + γ0 ^ 2 * c1 = a2 + γ0 * b2 + γ0 ^ 2 * c2)
    (e1 : a1 + γ1 * b1 + γ1 ^ 2 * c1 = a2 + γ1 * b2 + γ1 ^ 2 * c2)
    (e2 : a1 + γ2 * b1 + γ2 ^ 2 * c1 = a2 + γ2 * b2 + γ2 ^ 2 * c2) :
    a1 = a2 ∧ b1 = b2 ∧ c1 = c2 := by
  have d0 : a1 + γ0 * b1 + γ0 ^ 2 * c1 - (a2 + γ0 * b2 + γ0 ^ 2 * c2) = 0 :=
    sub_eq_zero.mpr e0
  have d1 : a1 + γ1 * b1 + γ1 ^ 2 * c1 - (a2 + γ1 * b2 + γ1 ^ 2 * c2) = 0 :=
    sub_eq_zero.mpr e1
  have d2 : a1 + γ2 * b1 + γ2 ^ 2 * c1 - (a2 + γ2 * b2 + γ2 ^ 2 * c2) = 0 :=
    sub_eq_zero.mpr e2
  have h10mul : (γ1 - γ0) * ((b1 - b2) + (γ0 + γ1) * (c1 - c2)) = 0 := by
    have h :
        (γ1 - γ0) * ((b1 - b2) + (γ0 + γ1) * (c1 - c2)) =
          (a1 + γ1 * b1 + γ1 ^ 2 * c1 - (a2 + γ1 * b2 + γ1 ^ 2 * c2)) -
            (a1 + γ0 * b1 + γ0 ^ 2 * c1 - (a2 + γ0 * b2 + γ0 ^ 2 * c2)) := by ring
    rw [h, d1, d0, sub_self]
  have h20mul : (γ2 - γ0) * ((b1 - b2) + (γ0 + γ2) * (c1 - c2)) = 0 := by
    have h :
        (γ2 - γ0) * ((b1 - b2) + (γ0 + γ2) * (c1 - c2)) =
          (a1 + γ2 * b1 + γ2 ^ 2 * c1 - (a2 + γ2 * b2 + γ2 ^ 2 * c2)) -
            (a1 + γ0 * b1 + γ0 ^ 2 * c1 - (a2 + γ0 * b2 + γ0 ^ 2 * c2)) := by ring
    rw [h, d2, d0, sub_self]
  have hdb1 : (b1 - b2) + (γ0 + γ1) * (c1 - c2) = 0 := eq_zero_of_isUnit_mul h10 h10mul
  have hdb2 : (b1 - b2) + (γ0 + γ2) * (c1 - c2) = 0 := eq_zero_of_isUnit_mul h20 h20mul
  have hdc : c1 - c2 = 0 := by
    apply eq_zero_of_isUnit_mul h12
    have h : (γ1 - γ2) * (c1 - c2) =
        ((b1 - b2) + (γ0 + γ1) * (c1 - c2)) -
          ((b1 - b2) + (γ0 + γ2) * (c1 - c2)) := by ring
    rw [h, hdb1, hdb2, sub_self]
  have hdb : b1 - b2 = 0 := by
    have h : b1 - b2 =
        ((b1 - b2) + (γ0 + γ1) * (c1 - c2)) - (γ0 + γ1) * (c1 - c2) := by ring
    rw [h, hdb1, hdc, mul_zero, sub_zero]
  have hda : a1 - a2 = 0 := by
    have h : a1 - a2 =
        (a1 + γ0 * b1 + γ0 ^ 2 * c1 - (a2 + γ0 * b2 + γ0 ^ 2 * c2)) -
          γ0 * (b1 - b2) - γ0 ^ 2 * (c1 - c2) := by ring
    rw [h, d0, hdb, hdc, mul_zero, mul_zero, sub_zero, sub_zero]
  exact ⟨sub_eq_zero.mp hda, sub_eq_zero.mp hdb, sub_eq_zero.mp hdc⟩

/-- On `ℤ × ℤ` the opening scalar `(1, 0)` is a zero-divisor, so it is not a unit
and cannot be cancelled in a batch extractor. -/
theorem plonkup_nonunit_ring_obstruction :
    let z : ℤ × ℤ := (1, 0)
    let w : ℤ × ℤ := (0, 1)
    z * w = 0 ∧ z ≠ 0 ∧ w ≠ 0 := by
  refine ⟨rfl, ?_, ?_⟩
  · intro hz
    exact one_ne_zero (congrArg Prod.fst hz)
  · intro hw
    exact one_ne_zero (congrArg Prod.snd hw)

end VerifiedPlonKup.PlonKupSoundnessExtractor
