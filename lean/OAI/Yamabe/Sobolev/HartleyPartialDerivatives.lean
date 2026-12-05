module

public import OAI.Yamabe.Sobolev.HartleyKernel
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.ParametricIntegral

namespace OAI

/-!
# Hartley coefficients of a partial derivative

`hartleyCoefficient_partial` is integration by parts in one coordinate. It need not be
assumed that the function is differentiable in other coordinates.
-/

public section
noncomputable section

namespace Yamabe.Sobolev

open Filter Topology MeasureTheory Yamabe.Manifolds
open scoped Real

variable {ι E : Type*} [Fintype ι]
variable [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Angular frequency as real covector. -/
def casFreq (n : ι → ℤ) : (ι → ℝ) →L[ℝ] ℝ :=
  ∑ i, (2 * π * (n i : ℝ)) • ContinuousLinearMap.proj i

lemma casFreq_apply (n : ι → ℤ) (v : ι → ℝ) :
    casFreq n v = ∑ i, (2 * π * (n i : ℝ)) * v i := by
  simp [casFreq]

lemma casFreq_neg (n : ι → ℤ) :
    casFreq (-n) = -casFreq n := by
  ext v
  simp [casFreq_apply]

lemma casFreq_single [DecidableEq ι] (n : ι → ℤ) (i : ι) :
    casFreq n (Pi.single i 1) = 2 * π * (n i : ℝ) := by
  simp [casFreq_apply, Pi.single_apply]

lemma hasFDerivAt_cas_twrap (n : ι → ℤ) (x : ι → ℝ) :
    HasFDerivAt (cas n ∘ torusQuotient)
      (cas (-n) (torusQuotient x) • casFreq n) x := by
  have e (m : ι → ℤ) (y : ι → ℝ) :
      cas m (torusQuotient y) = Real.cos (casFreq m y) + Real.sin (casFreq m y) := by
    simp [cas_twrap, casFreq_apply, Finset.mul_sum, mul_assoc]
  simp only [Function.comp_def, e, casFreq_neg, neg_apply,
    Real.cos_neg, Real.sin_neg]
  rw [add_comm, add_smul]
  exact (casFreq n).hasFDerivAt.cos.add (casFreq n).hasFDerivAt.sin

variable [DecidableEq ι]

lemma hasDerivAt_axis
    {f : UnitAddTorus ι → E} {x : ι → ℝ} {L : (ι → ℝ) →L[ℝ] E}
    (hf : HasFDerivAt (f ∘ torusQuotient) L x) (i : ι) :
    HasDerivAt (fun r : ℝ => f (torusQuotient x + torusQuotient (Pi.single i r)))
      (L (Pi.single i 1)) 0 := by
  have h : HasDerivAt (fun r : ℝ => x + Pi.single i r) (Pi.single i 1) 0 :=
    (ContinuousLinearMap.single ℝ (fun _ : ι => ℝ) i).hasFDerivAt.hasDerivAt.const_add x
  have hf' : HasFDerivAt (f ∘ torusQuotient) L (x + Pi.single i 0) := by simpa
  simpa only [Function.comp_def, torusQuotient_add] using hf'.comp_hasDerivAt 0 h

lemma integral_partial_zero
    (i : ι) {f g : UnitAddTorus ι → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, HasDerivAt (fun r : ℝ => f (x + torusQuotient (Pi.single i r))) (g x) 0) :
    (∫ x, g x) = 0 := by
  let a (r : ℝ) := torusQuotient (Pi.single i r)
  have shift (x : UnitAddTorus ι) (r t : ℝ) : x + a r + a (t-r) = x + a t := by
    rw [add_assoc]
    simp [a, ← torusQuotient_add, ← Pi.single_add]
  let F r x := f (x + a r)
  let G r x := g (x + a r)
  have hd (x : UnitAddTorus ι) (r : ℝ) :
      HasDerivAt (fun t => F t x) (G r x) r := by
    have hr : HasDerivAt (fun t => f (x + a r + a t)) (G r x) (r-r) := by
      simp only [sub_self]
      exact h (x + a r)
    simpa [Function.comp_def, shift, F] using
      hr.scomp (h := fun t => t-r) r ((hasDerivAt_id' r).sub_const r)
  obtain ⟨C,b⟩ := isCompact_univ.exists_bound_of_continuousOn hg.continuousOn
  have hF r : Integrable (F r) volume :=
    (hf.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have hG : Integrable (G 0) volume :=
    (hg.comp (continuous_id.add continuous_const)).integrable_of_hasCompactSupport
      (.of_compactSpace _)
  have H : HasDerivAt (fun r => ∫ x, F r x) (∫ x, G 0 x) 0 :=
    (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F' := G)
      Filter.univ_mem (Eventually.of_forall fun r => (hF r).aestronglyMeasurable)
      (hF 0) hG.aestronglyMeasurable
      (Eventually.of_forall fun x r _ => b _ (Set.mem_univ _)) (integrable_const C)
      (Eventually.of_forall fun x r _ => hd x r)).2
  simp only [F, G, integral_add_right_eq_self] at H
  exact H.unique (hasDerivAt_const _ _)

/-- Hartley coefficients turn a classical partial derivative into a multiplier
and a reflection. -/
lemma hartleyCoefficient_partial
    (i : ι) {f g : UnitAddTorus ι → E} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ x, HasDerivAt (fun r : ℝ => f (x + torusQuotient (Pi.single i r))) (g x) 0)
    (n : ι → ℤ) :
    hartleyCoefficient g n = -(2 * π * (n i : ℝ)) • hartleyCoefficient f (-n) := by
  let c := 2 * π * (n i : ℝ)
  have h1 : Continuous (fun x => cas n x • g x) := by fun_prop
  have h2 : Continuous (fun x => c • (cas (-n) x • f x)) := by fun_prop
  have h0 : (∫ x, cas n x • g x + c • (cas (-n) x • f x)) = 0 := by
    apply integral_partial_zero i (f := fun x => cas n x • f x) (by fun_prop) (h1.add h2)
    intro x
    obtain ⟨x,rfl⟩ := torusQuotient_surjective x
    have hx := hasDerivAt_axis (hasFDerivAt_cas_twrap n x) i
    simpa [casFreq_single, c, smul_smul, mul_comm] using hx.fun_smul (h (torusQuotient x))
  rw [integral_add
      (h1.integrable_of_hasCompactSupport (.of_compactSpace _))
      (h2.integrable_of_hasCompactSupport (.of_compactSpace _)),
    integral_smul] at h0
  rw [neg_smul]
  exact eq_neg_of_add_eq_zero_left h0

end Yamabe.Sobolev

end

end

end OAI
