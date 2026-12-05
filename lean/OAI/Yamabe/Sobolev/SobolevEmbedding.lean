module

public import OAI.Yamabe.Sobolev.HartleyPartialDerivatives
public import OAI.Yamabe.Sobolev.Eval
public import OAI.Yamabe.Sobolev.ModeDerivatives
import OAI.Yamabe.Sobolev.CompactEmbedding
import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension

namespace OAI

/-!
# Sobolev embedding with derivatives, and smooth functions

* `Modes.hasFDerivAt_eval`: identification of the Fourier multiplier
  with the actual derivative
* `Modes.contDiff_evalAt`, `Modes.contDiff_eval_joint`: regularity with
  parameters
* `weightedSquareSummable_hartleyCoefficient_of_contDiff`, `weightedSquareSummable_hartleyCoefficient_of_contDiff_infty`: a smooth
  function is Sobolev
-/

public section
noncomputable section
namespace Yamabe.Sobolev

open Yamabe.Manifolds
open scoped ContDiff

variable {ι : Type*} [Fintype ι]

lemma continuous_of_comp_twrap {F : Type*} [TopologicalSpace F]
    {f : UnitAddTorus ι → F} (hf : Continuous (f ∘ torusQuotient)) :
    Continuous f := by
  rw [continuous_iff_continuousAt]
  intro x
  have hs : ContinuousAt (fun y => torusLog (y-x) + torusLog x) x := by
    apply ContinuousAt.add _ continuousAt_const
    exact (continuousAt_torusLog (by simp)).comp (continuousAt_id.sub continuousAt_const)
  simpa [Function.comp_def, torusQuotient_add] using hf.continuousAt.comp hs

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {s t : ℝ}

lemma weightedSquareSummable_hartleyCoefficient_of_partial [DecidableEq ι]
    {f : UnitAddTorus ι → E} {g : ι → UnitAddTorus ι → E}
    (hf : Continuous f) (hg : ∀ i, Continuous (g i))
    (hd : ∀ i x, HasDerivAt (fun r : ℝ => f (x + torusQuotient (Pi.single i r))) (g i x) 0)
    (hma : WeightedSquareSummable t (hartleyCoefficient f)) (hmb : ∀ i, WeightedSquareSummable t (hartleyCoefficient (g i)))
    (hle : s ≤ t + 1) :
    WeightedSquareSummable s (hartleyCoefficient f) := by
  let a : Modes ι E t := ⟨_,hma⟩
  let b (i : ι) : Modes ι E t := ⟨_,hmb i⟩
  change WeightedSquareSummable s a.coef
  rw [← Modes.coef_ungraph hle a b (fun i n => hartleyCoefficient_partial i hf (hg i) (hd i) n)]
  exact Modes.mem _

lemma weightedSquareSummable_hartleyCoefficient_of_contDiff [FiniteDimensional ℝ E] {k : ℕ}
    {f : UnitAddTorus ι → E}
    (hf : ContDiff ℝ k (f ∘ torusQuotient)) (hs : s ≤ (k : ℝ)) :
    WeightedSquareSummable s (hartleyCoefficient f) := by
  classical
  induction k generalizing f s with
  | zero =>
    exact (weightedSquareSummable_zero_hartleyCoefficient (continuous_of_comp_twrap hf.continuous)).mono (by simpa using hs)
  | succ k ih =>
    rw [Nat.cast_succ] at hf hs
    obtain ⟨hd, -, hcd⟩ := contDiff_succ_iff_fderiv_apply.mp hf
    let g (i : ι) (x : UnitAddTorus ι) :=
      deriv (fun r : ℝ => f (x + torusQuotient (Pi.single i r))) 0
    have eg (i : ι) (x : ι → ℝ) :
        g i (torusQuotient x) = fderiv ℝ (f ∘ torusQuotient) x (Pi.single i 1) :=
      (hasDerivAt_axis (hd x).hasFDerivAt i).deriv
    have hg (i : ι) : ContDiff ℝ k (g i ∘ torusQuotient) := by
      simp only [Function.comp_def, eg]
      exact hcd _
    refine weightedSquareSummable_hartleyCoefficient_of_partial (continuous_of_comp_twrap hf.continuous)
      (fun i => continuous_of_comp_twrap (hg i).continuous) ?_
      (ih (hf.of_le (le_self_add)) le_rfl) (fun i => ih (hg i) le_rfl) hs
    intro i x
    obtain ⟨x,rfl⟩ := torusQuotient_surjective x
    rw [eg]
    exact hasDerivAt_axis (hd x).hasFDerivAt i

lemma weightedSquareSummable_hartleyCoefficient_of_contDiff_infty [FiniteDimensional ℝ E]
    {f : UnitAddTorus ι → E}
    (hf : ContDiff ℝ ∞ (f ∘ torusQuotient)) (s : ℝ) :
    WeightedSquareSummable s (hartleyCoefficient f) := by
  obtain ⟨k,hk⟩ := exists_nat_gt s
  exact weightedSquareSummable_hartleyCoefficient_of_contDiff (contDiff_infty.mp hf k) hk.le

namespace Modes

/-- Whole spatial gradient. -/
def spatial (hle : t + 1 ≤ s) :
    Modes ι E s →L[ℝ] Modes ι ((ι → ℝ) →L[ℝ] E) t :=
  ∑ i, (map (ContinuousLinearMap.smulRightL ℝ _ E
    (ContinuousLinearMap.proj i))).comp (derivative hle i)

lemma coef_spatial (hle : t + 1 ≤ s) (a : Modes ι E s) (n : ι → ℤ) :
    (spatial hle a).coef n = (-casFreq n).smulRight (a.coef (-n)) := by
  ext v
  simp [spatial, casFreq_apply, Finset.sum_smul, smul_smul, mul_comm]

lemma spatial_axis [DecidableEq ι] (hle : t + 1 ≤ s) (a : Modes ι E s) (i : ι) :
    map (ContinuousLinearMap.apply ℝ E (Pi.single i 1)) (spatial hle a) = derivative hle i a := by
  ext
  simp [coef_spatial, casFreq_single]

lemma spatial_single (hle : t + 1 ≤ s) (n : ι → ℤ) (v : E) :
    spatial hle (single n v) = single (-n) ((casFreq n).smulRight v) := by
  apply coef_injective
  funext m
  rw [coef_spatial]
  by_cases h : m = -n
  · subst m; simp [casFreq_neg]
  · have h' : -m ≠ n := fun he => h (by rw [← he, neg_neg])
    ext
    simp [coef_single_of_ne h, coef_single_of_ne h']

lemma eval_single (n : ι → ℤ) (v : E) (x : UnitAddTorus ι) :
    (single (s := s) n v).eval x = cas n x • v := by
  rw [eval, synthesize, tsum_eq_single n]
  · rw [coef_single_self]
  intro m hm
  rw [coef_single_of_ne hm, smul_zero]

lemma eval_lower (hle : t ≤ s) (a : Modes ι E s) :
    (lower hle a).eval = a.eval := by
  simp [eval]

variable [FiniteDimensional ℝ E]

def evalAt (hs : (Fintype.card ι : ℝ) / 2 < s) (x : UnitAddTorus ι) :
    Modes ι E s →L[ℝ] E :=
  (ContinuousMap.evalCLM ℝ x).comp (toContinuous hs)

@[simp] lemma evalAt_apply (hs : (Fintype.card ι : ℝ) / 2 < s)
    (x : UnitAddTorus ι) (a : Modes ι E s) :
    evalAt hs x a = a.eval x := by
  simp [evalAt]

private lemma compact_transfer
    {X A B C : Type*} [TopologicalSpace X]
    [NormedAddCommGroup A] [NormedSpace ℝ A]
    [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C]
    {F : X → A →L[ℝ] C}
    (L : A →L[ℝ] B) (hc : IsCompactOperator L)
    {g : B × X → C} (hg : Continuous g)
    (hF : ∀ x a, F x a = g (L a, x)) :
    Continuous F := by
  obtain ⟨K,hK,hLK⟩ := IsCompactOperator.image_closedBall_subset_compact
    (f := L.toLinearMap) hc 1
  apply continuous_iff_continuousAt.mpr
  intro x
  rw [ContinuousAt, Metric.tendsto_nhds]
  intro ε hε
  let U := {p | dist (g p) (g (p.1,x)) < ε / 2}
  have ho : IsOpen U := isOpen_lt (hg.dist (hg.comp
    (continuous_fst.prodMk continuous_const))) continuous_const
  have hu : K ×ˢ {x} ⊆ U := by
    rintro ⟨a,y⟩ ⟨-,rfl⟩; simpa [U] using hε
  obtain ⟨S,V,-,hV,hS,hx,h⟩ := generalized_tube_lemma hK isCompact_singleton ho hu
  filter_upwards [hV.mem_nhds (hx rfl)] with y hy
  rw [dist_eq_norm]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  apply ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity)
  intro a ha
  rw [sub_apply, hF, hF, ← dist_eq_norm]
  apply le_of_lt
  exact h (show (L a,y) ∈ S ×ˢ V from
    ⟨hS (hLK ⟨a, by simp [ha], rfl⟩), hy⟩)

/-- Continuity in operator norm, via compact embedding to a slightly lower order. -/
lemma continuous_evalAt (hs : (Fintype.card ι : ℝ) / 2 < s) :
    Continuous (evalAt (E := E) hs) := by
  obtain ⟨t, ht, hts⟩ := exists_between hs
  exact compact_transfer (lower (ι := ι) (E := E) hts.le)
    (isCompactOperator_lower hts) (continuous_eval_uncurry ht)
    (fun x a => by simp [eval_lower])

omit [FiniteDimensional ℝ E] in
private lemma probe_ext
    (u v : Modes ι E s →L[ℝ] E)
    (h : ∀ n x, u (single n x) = v (single n x)) :
    u = v := by
  ext a
  exact (u.hasSum a.hasSum_single).unique
    ((v.hasSum a.hasSum_single).congr_fun fun n => h n _)

private lemma hasFDerivAt_probe
    (hs : (Fintype.card ι : ℝ) / 2 < s)
    (hle : t + 1 ≤ s) (ht : (Fintype.card ι : ℝ) / 2 < t)
    (n : ι → ℤ) (v : E)
    (x : ι → ℝ) :
    HasFDerivAt
      (ContinuousLinearMap.apply ℝ E (single n v) ∘ (evalAt hs ∘ torusQuotient))
      ((ContinuousLinearMap.apply ℝ E (single n v)).comp
        ((evalAt ht (torusQuotient x)).comp (spatial hle)).flip) x := by
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply, evalAt_apply, eval_single]
  apply ((hasFDerivAt_cas_twrap n x).smul_const v).congr_fderiv
  ext
  simp [spatial_single, eval_single, smul_smul]

-- Prove operator-valued differentiability by testing on single modes.
-- The following general FTC observation justifies the test.
open Filter Topology MeasureTheory in
private lemma hasFDerivAt_probe_family
    {X Y Z κ : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] [CompleteSpace Z]
    (P : κ → Y →L[ℝ] Z)
    (hsep : ∀ a b, (∀ k, P k a = P k b) → a = b)
    {f : X → Y} {D : X → X →L[ℝ] Y}
    (hc : Continuous D)
    (hd : ∀ k x, HasFDerivAt (P k ∘ f) ((P k).comp (D x)) x)
    (x : X) :
    HasFDerivAt f (D x) x := by
  let A y := ∫ t in (0:ℝ)..1, D (x + t • (y - x))
  have hA : Continuous A :=
    intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (by unfold Function.uncurry; fun_prop) continuous_const
  have Ax : A x = D x := by simp [A]
  have e (y : X) : f y - f x = A y (y-x) := by
    apply hsep
    intro k
    let L := (P k).comp (ContinuousLinearMap.apply ℝ Y (y-x))
    let g (t : ℝ) := x + t • (y-x)
    have h (t : ℝ) : HasDerivAt (P k ∘ f ∘ g) (L (D (g t))) t :=
      (hd k (g t)).comp_hasDerivAt t (f := g) (by
        simpa [g] using ((hasDerivAt_id' t).smul_const (y-x)).const_add x)
    rw [map_sub]
    change _ = L (∫ t in (0:ℝ)..1, D (g t))
    have hg : Continuous g := by unfold g; fun_prop
    rw [← L.intervalIntegral_comp_comm (f := fun t => D (g t))
        ((hc.comp hg).intervalIntegrable _ _),
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => h t)
        (((L.continuous.comp hc).comp hg).intervalIntegrable _ _)]
    simp [g]
  rw [hasFDerivAt_iff_isLittleO, Asymptotics.isLittleO_iff]
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp hA.continuousAt ε hε] with y hy
  rw [Ax, dist_eq_norm] at hy
  rw [e, ← sub_apply]
  exact ((A y - D x).le_opNorm _).trans (mul_le_mul_of_nonneg_right hy.le (norm_nonneg _))

lemma hasFDerivAt_evalAt
    (hs : (Fintype.card ι : ℝ) / 2 < s)
    (hle : t + 1 ≤ s) (ht : (Fintype.card ι : ℝ) / 2 < t)
    (x : ι → ℝ) :
    HasFDerivAt (evalAt (E := E) hs ∘ torusQuotient)
      ((evalAt ht (torusQuotient x)).comp (spatial hle)).flip x := by
  let R (x : ι → ℝ) := (evalAt ht (torusQuotient x)).comp (spatial (E := E) hle)
  have hc : Continuous R :=
    ((continuous_evalAt ht).comp continuous_torusQuotient).clm_comp continuous_const
  let P (p : (ι → ℤ) × E) :=
    ContinuousLinearMap.apply ℝ E (single (s := s) p.1 p.2)
  exact hasFDerivAt_probe_family P (D := fun x => (R x).flip)
    (fun a b h => probe_ext a b fun n v => h (n,v))
    ((ContinuousLinearMap.flipₗᵢ ℝ _ _ _).continuous.comp hc)
    (fun p => hasFDerivAt_probe hs hle ht p.1 p.2) x

lemma hasFDerivAt_eval
    (a : Modes ι E s) (hle : t + 1 ≤ s) (ht : (Fintype.card ι : ℝ) / 2 < t)
    (x : ι → ℝ) :
    HasFDerivAt (a.eval ∘ torusQuotient) ((spatial hle a).eval (torusQuotient x)) x := by
  have hs : (Fintype.card ι : ℝ) / 2 < s := by linarith
  have h := (ContinuousLinearMap.apply ℝ E a).hasFDerivAt.comp x
    (hasFDerivAt_evalAt hs hle ht x)
  simp only [Function.comp_def, ContinuousLinearMap.apply_apply, evalAt_apply] at h
  apply h.congr_fderiv
  ext
  simp

lemma eval_spatial_axis [DecidableEq ι]
    (hle : t + 1 ≤ s) (ht : (Fintype.card ι : ℝ) / 2 < t)
    (a : Modes ι E s) (x : UnitAddTorus ι) (i : ι) :
    (spatial hle a).eval x (Pi.single i 1) = (derivative hle i a).eval x := by
  rw [← spatial_axis, eval_map ht]
  rfl

lemma hasDerivAt_eval [DecidableEq ι]
    (a : Modes ι E s) (hle : t + 1 ≤ s) (ht : (Fintype.card ι : ℝ) / 2 < t)
    (x : UnitAddTorus ι) (i : ι) :
    HasDerivAt (fun r : ℝ => a.eval (x + torusQuotient (Pi.single i r)))
      ((derivative hle i a).eval x) 0 := by
  obtain ⟨x,rfl⟩ := torusQuotient_surjective x
  rw [← eval_spatial_axis _ ht]
  exact hasDerivAt_axis (hasFDerivAt_eval a hle ht x) i

lemma contDiff_evalAt {k : ℕ}
    (hs : (Fintype.card ι : ℝ) / 2 < s)
    (hk : (Fintype.card ι : ℝ) / 2 + k < s) :
    ContDiff ℝ k (evalAt (E := E) hs ∘ torusQuotient) := by
  induction k generalizing s with
  | zero =>
    rw [Nat.cast_zero, contDiff_zero]
    exact (continuous_evalAt hs).comp continuous_torusQuotient
  | succ k ih =>
    rw [Nat.cast_succ] at hk ⊢
    have ht : (Fintype.card ι : ℝ) / 2 < s - 1 := by
      linarith [Nat.cast_nonneg (α := ℝ) k]
    have hle : s - 1 + 1 ≤ s := by linarith
    have h := hasFDerivAt_evalAt (E := E) hs hle ht
    refine contDiff_succ_iff_fderiv_apply.mpr
      ⟨fun x => (h x).differentiableAt, by simp, ?_⟩
    intro v
    let L : Modes ι E s →L[ℝ] Modes ι E (s - 1) :=
      (map (ContinuousLinearMap.apply ℝ E v)).comp (spatial hle)
    have eq (x : ι → ℝ) :
        fderiv ℝ (evalAt (E := E) hs ∘ torusQuotient) x v =
          (evalAt ht (torusQuotient x)).comp L := by
      rw [(h x).fderiv]
      ext
      simp [L, eval_map ht]
    simp_rw [eq]
    exact (ih ht (by linarith)).clm_comp contDiff_const

lemma contDiff_eval {k : ℕ}
    (a : Modes ι E s) (hk : (Fintype.card ι : ℝ) / 2 + k < s) :
    ContDiff ℝ k (a.eval ∘ torusQuotient) := by
  have hs : (Fintype.card ι : ℝ) / 2 < s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa [Function.comp_def] using (contDiff_evalAt hs hk).clm_apply
    (contDiff_const (c := a))

lemma contDiff_eval_joint {k : ℕ}
    (hk : (Fintype.card ι : ℝ) / 2 + k < s) :
    ContDiff ℝ k (fun p : Modes ι E s × (ι → ℝ) => p.1.eval (torusQuotient p.2)) := by
  have hs : (Fintype.card ι : ℝ) / 2 < s := by linarith [Nat.cast_nonneg (α := ℝ) k]
  simpa [Function.comp_def] using
    ((contDiff_evalAt (E := E) hs hk).comp contDiff_snd).clm_apply contDiff_fst

end Modes
end Yamabe.Sobolev

end

end

end OAI
