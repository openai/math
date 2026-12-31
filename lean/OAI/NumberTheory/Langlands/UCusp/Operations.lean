module

public import OAI.NumberTheory.Langlands.AutCentral
public import OAI.NumberTheory.Langlands.HilbDual.DetTwist

/-!
# Identities for cuspidal duals, twists and shifts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.UCusp

open Langlands

open _root_.MeasureTheory Filter Topology
open Langlands.MGL

variable {F : Type} [Field F] [NumberField F] {n : ℕ}

local notation "G" => MGL n (Adele F)

open Langlands.HeckeChar

variable (π : UCusp F n)

lemma twist_congr {χ η : HeckeChar F} {hχ : χ.IsUnitary} {hη : η.IsUnitary} (h : χ = η) :
    π.twist χ hχ = π.twist η hη := by cases h; rfl

lemma rep_twist (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (π.twist χ hχ).rep.IsIso (π.rep.twist (χ.comp (classDet n F))) :=
  π.base.rep_twist _ (fun _ => hχ _)

lemma dual_dual : π.dual.dual = π := UCusp.ext π.base.dual_dual

lemma twist_one : π.twist 1 ContinuousMonoidHom.IsUnitary.one = π := UCusp.ext π.base.twist_one

lemma twist_twist (χ η : HeckeChar F) (hχ : χ.IsUnitary) (hη : η.IsUnitary) :
    (π.twist χ hχ).twist η hη = π.twist (χ * η) (hχ.mul hη) := by
  apply UCusp.ext
  erw [base_twist, base_twist, HilbDual.twist_twist]
  rfl

lemma dual_twist (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (π.twist χ hχ).dual = π.dual.twist χ⁻¹ hχ.inv := by
  apply UCusp.ext
  erw [base_dual, base_twist, HilbDual.dual_twist]
  rfl

lemma central_dual : π.dual.central = π.central⁻¹ := by
  apply onIdele_injective
  rw [onIdele_inv, central_onIdele, central_onIdele, base_dual, HilbDual.central_dual]


lemma central_twist (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (π.twist χ hχ).central = π.central * χ ^ n := by
  apply onIdele_injective
  erw [onIdele_mul, central_onIdele, central_onIdele, base_twist', HilbDual.central_detTwist]
  congr 1
  exact ContinuousMonoidHom.ext fun _ => by simp [onIdele_apply]

lemma dual_shift (t : ℝ) : (π.shift t).dual = π.dual.shift (-t) := by
  unfold shift
  erw [dual_twist]
  exact twist_congr _ (by simp)

lemma shift_zero : π.shift 0 = π :=
  (twist_congr π (by simp)).trans π.twist_one

lemma shift_shift (s t : ℝ) : (π.shift s).shift t = π.shift (s + t) := by
  unfold shift
  erw [twist_twist]
  exact twist_congr _ (by rw [Complex.ofReal_add, mul_add, normPow_add])

lemma centered_dual_iff [NeZero n] : π.dual.Centered ↔ π.Centered := by
  rw [centered_iff, centered_iff, central_dual, param_inv, neg_eq_zero]

private lemma param_pow (χ : HeckeChar F) (n : ℕ) : (χ ^ n).param = n * χ.param := by
  induction n with
  | zero => simp
  | succ n ih => simp [pow_succ, ih, add_mul]


lemma param_central_twist (χ : HeckeChar F) (hχ : χ.IsUnitary) :
    (π.twist χ hχ).central.param = π.central.param + n * χ.param := by
  rw [central_twist, param_mul, param_pow]

end OAI.NumberTheory.Langlands.UCusp
