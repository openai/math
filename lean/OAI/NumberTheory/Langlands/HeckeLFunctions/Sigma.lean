module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Complex
public import OAI.NumberTheory.Langlands.QuatStr.Sigma
import OAI.NumberTheory.Langlands.QuatStr.Rank

/-!
# Weights of alternating tensors

Paper 3 (`ring:weights`), coordinate formulas on generators. For spaces
with several legs the mixed formula has two terms.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions

open Analysis.Langlands

open InnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  (Q : QuatStr E) (n : ℕ)

/-- Coordinatewise quaternionic structure. -/
def legQuat : QuatStr (Legs n E) where
  J := {
    toFun := fun x => WithLp.toLp 2 fun i => Q.J (x i)
    invFun := fun x => WithLp.toLp 2 fun i => Q.J.symm (x i)
    left_inv := by intro; ext; simp only [LinearIsometryEquiv.symm_apply_apply]
    right_inv := by intro; ext; simp only [LinearIsometryEquiv.apply_symm_apply]
    map_add' := by intros; ext; exact map_add _ _ _
    map_smul' := by intro z x; ext i; exact map_smulₛₗ Q.J z (x i)
    norm_map' := (LinearIsometryEquiv.piLpCongrRight 2 (fun _ => Q.actJ)).norm_map
  }
  sq := by intro x; ext i; exact Q.sq (x i)

variable {n}

lemma legQuat_J (x : Legs n E) (i : Fin n) : (legQuat Q n).J x i = Q.J (x i) := by rfl

lemma legQuat_act (q : Q4) (x : Legs n E) (i : Fin n) :
    (legQuat Q n).act q x i = Q.act q (x i) := by cases q <;> rfl

variable [CompleteSpace E]

attribute [local instance] InnerProductSpace.complexToReal

lemma wtT_mul_act (q : Q4) (x y : Legs n E) :
    wtT Q (PSquare.mul ℝ ((legQuat Q n).act q x) ((legQuat Q n).act q y)) =
      wtT Q (PSquare.mul ℝ x y) := by
  apply Prod.ext
  · funext i
    simp only [wtT_mul_fst, legQuat_act, LinearIsometryEquiv.inner_map_map]
  · funext p
    simp only [wtT_mul_snd, legQuat_act, QuatStr.proj_rankOne_act]

lemma wtT_avg (x y : Legs n E) :
    wtT Q ((legQuat Q n).avg x y) = wtT Q (PSquare.mul ℝ x y) := by
  rw [QuatStr.avg_apply, map_smul, map_sum]
  simp_rw [wtT_mul_act]
  rw [Finset.sum_const, Finset.card_univ, Q4.card, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
  norm_num

lemma wtTC_sigma_fst (x y : Legs n E) (i : Fin n) :
    (wtTC Q ((legQuat Q n).sigma x y)).1 i = Q.omega (x i) (y i) := by
  rw [wtTC_fst, QuatStr.sigma_re, QuatStr.sigma_im, wtT_avg, map_neg, wtT_avg,
    Prod.fst_neg, Pi.neg_apply, wtT_mul_fst, wtT_mul_fst, legQuat_J, QuatStr.omega_apply]
  refine Complex.ext rfl ?_
  change - (⟪Q.J (x i), Complex.I • y i⟫_ℂ).re = _
  simp [inner_smul_right]

omit [CompleteSpace E] in
private lemma proj_rankOne_JI (v u : E) :
    Q.proj (rankOne ℝ (Q.J v) (Complex.I • u)) =
      -Q.proj (rankOne ℝ (Complex.I • v) (Q.J u)) := by
  rw [QuatStr.proj_rankOne_J, QuatStr.J_I, map_neg, map_neg, neg_neg, QuatStr.proj_rankOne_I]

lemma wtTC_sigma_snd (x y : Legs n E) (p : PairIdx n) (z : E) :
    (wtTC Q ((legQuat Q n).sigma x y)).2 p z =
      (2 : ℂ)⁻¹ • (Q.omega (x p.i) z • y p.j - Q.omega (y p.i) z • x p.j) := by
  rw [wtTC_snd, QuatStr.sigma_re, QuatStr.sigma_im, wtT_avg, map_neg, wtT_avg,
    Prod.snd_neg, Pi.neg_apply, wtT_mul_snd, wtT_mul_snd]
  simp only [legQuat_J, PiLp.smul_apply]
  rw [proj_rankOne_JI, QuatStr.proj_rankOne_J]
  simp only [add_apply, neg_apply, smul_apply, smul_neg, smul_add]
  rw [smul_sub, QuatStr.omega_apply, QuatStr.omega_apply, ← Q.proj_rankOne_complex_sub,
    ← Q.proj_rankOne_complex_sub]
  abel

end OAI.NumberTheory.Langlands.HeckeLFunctions
