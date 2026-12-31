module

public import OAI.NumberTheory.Langlands.HilbRepOps
public import OAI.NumberTheory.Langlands.HilbRep.SemiTopology
public import OAI.NumberTheory.Langlands.HilbRep.Map
public import Mathlib.Topology.Algebra.Group.Units
import OAI.LieTheory.Langlands.Units
import Mathlib.Analysis.Calculus.Deriv.Mul

/-!
# Smooth vectors under twist by a character
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HilbRep

open LieTheory.Langlands

open Filter Topology
open scoped ContDiff

variable {G : Type*} [Group G] [TopologicalSpace G] [IsMatrixLie G]
  (π : HilbRep G) (χ : G →ₜ* ℂˣ)

lemma smooth_char : LieTheory.Langlands.Smooth (fun g => (χ g : ℂ)) :=
  isC_val.comp_hom χ

def dChar : LieAlg G →L[ℝ] ℂ := leftD (fun g => (χ g : ℂ)) 1

def sTwistLin : π.Smooth →ₗ[ℂ] (π.twist χ).Smooth where
  toFun v := ⟨v.val, by
    simp_rw [π.twist_ρ]
    exact (smooth_char χ).smul v.property⟩
  map_add' _ _ := Smooth.ext rfl
  map_smul' _ _ := Smooth.ext rfl

private lemma d_sTwistLin (v : π.Smooth) (X : LieAlg G) :
    (π.twist χ).dρ X (π.sTwistLin χ v) =
      π.sTwistLin χ (π.dρ X v + dChar χ X • v) := by
  apply Smooth.ext
  apply ((π.twist χ).hasDerivAt_dρ X _).unique
  have h := (((smooth_char χ).isCAt 1).hasDerivAt (by simp) X).smul
    (π.hasDerivAt_dρ X v)
  simp only [one_mul, zero_smul, LieAlg.exp_zero, map_one, Units.val_one, one_smul] at h
  exact h

private lemma bound (n : ℕ) (v : π.Smooth) :
    (π.twist χ).semi n (π.sTwistLin χ v) ≤
      (1 + ‖dChar χ‖) ^ n * π.semi n v := by
  induction n generalizing v with
  | zero => rw [pow_zero, one_mul]; exact le_rfl
  | succ n ih =>
    let c := 1 + ‖dChar χ‖
    have hc : 1 ≤ c := le_add_of_nonneg_right (norm_nonneg _)
    have hc0 := zero_le_one.trans hc
    let s := π.semi (n+1) v
    have hs : 0 ≤ s := apply_nonneg _ _
    obtain ⟨hv, hd⟩ := (π.semi_succ_le_iff n v s).mp le_rfl
    rw [pow_succ, mul_assoc, semi_succ_le_iff]
    constructor
    · exact (ih v).trans (mul_le_mul_of_nonneg_left
        (hv.trans <| le_mul_of_one_le_left hs hc) (pow_nonneg hc0 _))
    intro X hx
    rw [d_sTwistLin]
    refine (ih _).trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg hc0 _))
    rw [add_mul, one_mul]
    refine (map_add_le_add _ _ _).trans (add_le_add (hd X hx) ?_)
    rw [map_smul_eq_mul]
    have hb : ‖dChar χ X‖ ≤ ‖dChar χ‖ :=
      ((dChar χ).le_opNorm X).trans (mul_le_of_le_one_right (norm_nonneg _) hx)
    exact mul_le_mul hb hv (apply_nonneg _ _) (norm_nonneg _)

/-- Transfer of smooth vectors to a twist, via identity on underlying spaces. -/
def sTwist : π.Smooth →L[ℂ] (π.twist χ).Smooth where
  toLinearMap := π.sTwistLin χ
  cont := by
    refine π.withSeminorms_semi.continuous_of_isBounded (π.twist χ).withSeminorms_semi
      _ (.of_real fun n => ⟨{n}, (1 + ‖dChar χ‖)^n, fun v => ?_⟩)
    simpa using bound π χ n v

lemma sTwist_val (v : π.Smooth) : (π.sTwist χ v).val = v.val := rfl

lemma dρ_sTwist (v : π.Smooth) (X : LieAlg G) :
    (π.twist χ).dρ X (π.sTwist χ v) =
      π.sTwist χ (π.dρ X v + dChar χ X • v) :=
  d_sTwistLin ..

lemma semi_sTwist_le (n : ℕ) (v : π.Smooth) :
    (π.twist χ).semi n (π.sTwist χ v) ≤
      (1 + ‖dChar χ‖) ^ n * π.semi n v :=
  bound ..

lemma sρ_sTwist (v : π.Smooth) (g : G) :
    (π.twist χ).sρ g (π.sTwist χ v) =
      (χ g : ℂ) • π.sTwist χ (π.sρ g v) := by
  apply Smooth.ext
  rfl

def undoTwist :
    (π.twist χ).Smooth →L[ℂ] π.Smooth := by
  let Q := (π.twist χ).twist χ⁻¹
  let I : Q →L[ℂ] π := ContinuousLinearMap.id _ _
  have h : Q.Intertwines π I := by
    intro g x
    change ((π.twist χ).twist χ⁻¹).ρ g x = π.ρ g x
    rw [twist_ρ, twist_ρ]
    rw [show χ⁻¹ g = (χ g)⁻¹ from rfl, Units.val_inv_eq_inv_val]
    exact inv_smul_smul₀ (χ g).ne_zero (π.ρ g x)
  exact (smoothMap I h).comp ((π.twist χ).sTwist χ⁻¹)

/-- Transfer as an equivalence. -/
def sTwistEquiv : π.Smooth ≃L[ℂ] (π.twist χ).Smooth where
  toLinearMap := (π.sTwist χ).toLinearMap
  invFun := undoTwist π χ
  left_inv _ := Smooth.ext rfl
  right_inv _ := Smooth.ext rfl
  continuous_toFun := (π.sTwist χ).continuous
  continuous_invFun := (undoTwist π χ).continuous

lemma sTwistEquiv_apply (v : π.Smooth) : π.sTwistEquiv χ v = π.sTwist χ v := rfl

lemma sTwistEquiv_symm_val (v : (π.twist χ).Smooth) :
    ((π.sTwistEquiv χ).symm v).val = v.val := rfl

lemma sTwist_bijective : Function.Bijective (π.sTwist χ) :=
  (π.sTwistEquiv χ).bijective

end OAI.NumberTheory.Langlands.HilbRep
