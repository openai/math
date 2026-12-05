module

public import OAI.Yamabe.Index.LiftedCharacter
public import OAI.Yamabe.Monopole.ChiralAction

namespace OAI

/-! Target character of the matter representation. -/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

noncomputable section

namespace Yamabe.Index.Character

open Monopole Dirac
open scoped NormedInstances Quaternion
local notation "tr" => LinearMap.trace ℝ _

open scoped ComplexConjugate
open Module (End)

private lemma doublet_mat (a : Sp1) :
    ∑ i, Sp1.mat a i i = (doublet a : ℂ) := by
  rw [Fin.sum_univ_two, Sp1.mat_00, Sp1.mat_11]
  apply Complex.ext <;> simp [doublet, Sp1.a_re, two_mul]

private lemma square_mat (b : Sp1) :
    ∑ i, Spinor.square (Sp1.mat b) i i = ((doublet b ^ 2 - 1 : ℝ) : ℂ) := by
  rw [Complex.ofReal_sub, Complex.ofReal_one, Complex.ofReal_pow, ← doublet_mat]
  rw [Fin.sum_univ_three, Fin.sum_univ_two]
  change b.a * b.a + (b.a * conj b.a + b.b * -conj b.b) + conj b.a * conj b.a =
    (b.a + conj b.a)^2 - 1
  linear_combination -b.ab_unit

private def entry (t : ℝ) : Weight → ℂ
  | .inl _ => 1
  | .inr _ => t

private def coord : Spinor ≃ₗ[ℝ] (Weight → ℂ) where
  toFun x := x
  invFun := Spinor.mk
  left_inv := Spinor.mk_eta
  right_inv f := funext (Spinor.mk_apply f)
  map_add' := fun x y => funext (Spinor.add_apply x y)
  map_smul' := by intro a x; ext i : 1; simp [Complex.real_smul]

private lemma weighted (A : Spinor.Mat) (f : End ℝ Spinor) (t : ℝ)
    (hf : ∀ x i, f x i = entry t i * Spinor.operator A x i) :
    tr f = 2 * (∑ i, entry t i * A i i).re := by
  refine tr_complex f coord _ ?_
  intro i z
  change f (Spinor.mk (Pi.single i z)) i = (entry t i * A i i) * z
  rw [hf, mul_assoc, Spinor.operator_apply, Finset.sum_eq_single i]
  · rw [Spinor.mk_apply, Pi.single_eq_same]
  · intro j _ ne
    rw [Spinor.mk_apply, Pi.single_eq_of_ne ne, mul_zero]
  · simp

private lemma triple {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]
    (t : ℂ) (a : α → ℂ) (b : β → ℂ) (c : γ → ℂ) :
    ∑ i, ∑ j, ∑ k, t * (a i * b j * c k) =
      t * ((∑ i, a i) * (∑ j, b j) * (∑ k, c k)) := by
  simp only [← Finset.mul_sum, ← Finset.sum_mul]

private lemma weighted_four (t : ℝ) (a b c : Sp1) :
    ∑ i, entry t i * Spinor.four a b c 1 i i =
      ((doublet a * doublet b * doublet c + t * (doublet a * (doublet b ^ 2 - 1) * 2) : ℝ) : ℂ) := by
  simp only [Fintype.sum_sum_type, Fintype.sum_prod_type, Spinor.four,
    Spinor.tensor_ll, Spinor.tensor_rr, entry]
  rw [triple, triple, square_mat]
  simp only [doublet_mat, map_one Sp1.diag, doublet_one, one_mul]
  push_cast
  rfl

private def scal : ℍ →ₐ[ℝ] End ℝ Spinor :=
  let c : (Spinor →L[ℝ] Spinor) →ₐ[ℝ] End ℝ Spinor :=
    AlgHom.ofLinearMap (ContinuousLinearMap.coeLM ℝ) rfl (fun _ _ => rfl)
  c.comp Spinor.scalar

private lemma cutTrace (k : K) (g : U) (t : ℝ)
    (L : End ℝ Spinor)
    (cut : ∀ x i, L x i = entry t i * x i)
    (comm : ∀ q x, L (Spinor.scalar q x) = Spinor.scalar q (L x)) :
    tr (L * (SpinGaugeGroup.neg (together k g)).toLinearMap) =
      doublet g.2 * (nodeTrace k g 0 * nodeTrace k g 1 * nodeTrace k g 2 +
        t * (nodeTrace k g 0 * (nodeTrace k g 1 ^ 2 - 1) * 2)) := by
  let f := L * (Spinor.gaugeLift (lift k g)).toLinearMap
  have eq : L * (SpinGaugeGroup.neg (together k g)).toLinearMap = scal g.2 * f := by
    apply LinearMap.ext
    intro x
    change L (SpinGaugeGroup.neg _ x) = Spinor.scalar _ (L (Spinor.gaugeLift _ x))
    rw [together, SpinGaugeGroup.neg_proj_apply, Spinor.spin_def, comm, Spinor.gauge_proj]
  have fc q x : f (scal q x) = scal q (f x) := by
    change L (Spinor.gaugeLift _ (Spinor.scalar _ _)) =
      Spinor.scalar _ (L (Spinor.gaugeLift _ _))
    rw [Spinor.gaugeLift_scalar, comm]
  have hf x i : f x i = entry t i * Spinor.operator (Spinor.gaugeMatrix (lift k g)) x i := by
    change L (Spinor.gaugeLift _ x) i = _
    rw [cut, Spinor.gaugeLift_eq, Spinor.gaugeLift0_def]
  rw [eq, tr_factor scal f fc, weighted _ f t hf]
  simp only [Spinor.gaugeMatrix_apply, lift, CoveringGaugeGroup.pr_mk, CoveringGaugeGroup.last_mk,
    weighted_four, Complex.ofReal_re]
  rw [← mul_assoc, mul_comm _ 2]
  rfl

public lemma matterTrace (k : K) (g : U) :
    tr (SpinGaugeGroup.neg (together k g)).toLinearMap = χM k g := by
  rw [← one_mul (SpinGaugeGroup.neg _).toLinearMap, cutTrace k g 1]
  · unfold χM χT
    ring
  · rintro x (i|i) <;> simp [entry]
  · intros; rfl

public lemma triTrace (k : K) (g : U) :
    tr (Spinor.tri.toLinearMap * (SpinGaugeGroup.neg (together k g)).toLinearMap) = χT k g := by
  rw [cutTrace k g 0]
  · rw [zero_mul, add_zero]; rfl
  · rintro x (i|i) <;> simp [entry]
  · exact fun q x => (Spinor.scalar_tri q x).symm

end Yamabe.Index.Character

end

end OAI
