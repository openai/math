module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel.RadialOps
public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.FiniteBase
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Moments on time slices at a prime
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel

open Set Filter Topology _root_.MeasureTheory

attribute [local irreducible] score

variable {D : Type} [Group D] [TopologicalSpace D] [MeasurableSpace D] [Setup D]
variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {K : Kernel D G} {E : Experiments D}

open scoped Analysis.Langlands.Frobenius
variable {Q : D →ₜ* G} {d : UDual G → ℝ} {p q t : ℝ}

/-- Adjusted state model at a prime. -/
structure Prime (K : Kernel D G) (E : Experiments D) (Q : D →ₜ* G)
    (d : UDual G → ℝ) : Prop extends K.Good E, K.FiniteLift Q, K.Radial d where
  branch : E.Branched

/-- Matrix reading from a measure on a slice. -/
def moment (Q : D →ₜ* G) (X : UDual G) (t : ℝ) (μ : Measure D) : X.Mat :=
  ∫ a in slice t, X.ρ (Q a) ∂μ

/-- The scalar coefficient at time zero. -/
def amp (K : Kernel D G) (Q : D →ₜ* G) (X : UDual G) (p q : ℝ) : ℂ :=
  tr X (moment Q X 0 (K.S p q 1 1))

variable [AtPrime D]

lemma slice_test (t) {f : D → ℝ} (cf : Continuous f) (hf : ∀ a, 0 ≤ f a) :
    NTest (slice t) ((slice t).indicator f) :=
  ⟨TestOn.of_compact ((isClopen_slice t).continuous_indicator cf)
    (isCompact_slice t) Subset.rfl (fun _ h => mem_of_indicator_ne_zero h),
    fun _ => indicator_nonneg (fun _ _ => hf _) _⟩

omit [AtPrime D] in
lemma ext_fin {μ ν : Measure D} [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (h : ∀ f : D → ℝ, Continuous f → (∀ x, 0 ≤ f x) →
      (∫ x, f x ∂μ) = ∫ x, f x ∂ν) : μ = ν :=
  have a (m : Measure D) [IsFiniteMeasure m] : LocalOn univ m :=
    ⟨by simp, fun _ _ _ => measure_lt_top _ _⟩
  (a μ).ext (a ν) isOpen_univ (fun _ hf => h _ hf.continuous hf.nonneg)

omit [AtPrime D] in
lemma int_slice {V : Type} [NormedAddCommGroup V]
    {μ : Measure D} (hμ : μ (slice t) < ⊤) {f : D → V} (cf : Continuous f) :
    IntegrableOn f (slice t) μ :=
  -- locally finite not required
  have : IsFiniteMeasure (μ.restrict (slice t)) := ⟨by simpa using hμ⟩
  have e : (μ.restrict (slice t)).restrict (slice t) = μ.restrict (slice t) := by
    simp [Measure.restrict_restrict (isCompact_slice t).measurableSet]
  show Integrable f (μ.restrict (slice t)) from e ▸ (show Integrable f ((μ.restrict (slice t)).restrict (slice t)) from
    cf.continuousOn.integrableOn_compact (isCompact_slice t))

omit [IsTopologicalGroup G] [CompactSpace G] in
lemma moment_test (Q : D →ₜ* G) (X : UDual G) (t : ℝ) (l : X.Mat →ₗ[ℝ] ℝ) :
    ∃ f g, NTest (slice t) f ∧ NTest (slice t) g ∧
      ∀ μ : Measure D, μ (slice t) < ⊤ →
        l (moment Q X t μ) = (∫ a, f a ∂μ) - ∫ a, g a ∂μ := by
  have c := (continuous_ρ X).comp Q.continuous
  let k a := l (X.ρ (Q a))
  have ck : Continuous k := l.continuous_of_finiteDimensional.comp c
  have cp : Continuous (fun a => max (k a) 0) := ck.max continuous_const
  have cn : Continuous (fun a => max (-k a) 0) := ck.neg.max continuous_const
  refine ⟨_, _, slice_test t cp (fun _ => le_max_right ..),
    slice_test t cn (fun _ => le_max_right ..), fun μ hμ => ?_⟩
  rw [integral_indicator (isCompact_slice t).measurableSet,
    integral_indicator (isCompact_slice t).measurableSet,
    ← integral_sub (int_slice hμ cp) (int_slice hμ cn)]
  refine (l.toContinuousLinearMap.integral_comp_comm (int_slice hμ c)).symm.trans
    (integral_congr_ae (Eventually.of_forall fun a => ?_))
  change k a = _
  dsimp
  rcases le_total (k a) 0 with h|h <;>
    simp [h]

lemma Prime.slice_fin (H : K.Prime E Q d) (hp : 0 < p) (hq : 0 < q)
    (x y : G) (t : ℝ) : K.S p q x y (slice t) < ⊤ :=
  (H.loc hp hq x y).fin (isCompact_slice t) (by rw [finite_allowed]; exact subset_univ _)

omit [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [AtPrime D] in
lemma slice_score {f : D → ℝ} (p q t : ℝ) (x y : G) :
    K.score p q ((slice t).indicator f) x y = ∫ a in slice t, f a ∂(K.S p q x y) := by
  rw [score, integral_indicator (isCompact_slice t).measurableSet]

namespace Prime

variable (H : K.Prime E Q d)
include H

lemma finite (hp : 0 < p) (hq : 0 < q) (x y : G) (t : ℝ) :
    IsFiniteMeasure ((K.S p q x y).restrict (slice t)) :=
  ⟨by simpa using H.slice_fin hp hq x y t⟩

omit [AtPrime D] in
lemma addr (ht : t ∈ range (time : D → ℝ)) (x : G) :
    ∃ a, time a = t ∧ Q a = x := by
  obtain ⟨a,rfl⟩ := ht
  obtain ⟨b,hb⟩ := H.onto ((Q a)⁻¹ * x)
  exact ⟨a*b, by simp [time_mul], by rw [map_mul,hb,mul_inv_cancel_left]⟩

set_option backward.isDefEq.respectTransparency.types false in
lemma slide (hp : 0 < p) (hq : 0 < q) (x y : G)
    (a b : D) (ha : time a = 0) (t : ℝ) :
    (K.S p q x y).restrict (slice t) =
      ((K.S p ((scale b)⁻¹ * q) (x * Q a) (y * Q b)).restrict (slice (t + time b))).map
        (fun u => a * u * b⁻¹) := by
  have sa : scale a = 1 := by simp [scale,ha]
  have := H.finite hp hq x y t
  have := H.finite hp (mul_pos (inv_pos.mpr (scale_pos b)) hq)
    (x * Q a) (y * Q b) (t + time b)
  apply ext_fin
  intro f cf hf
  have i : liftTest a b ((slice t).indicator f) =
      (slice (t+time b)).indicator (fun u => f (a*u*b⁻¹)) := by
    classical
    ext u
    simp only [liftTest, indicator, slice, mem_ofPred_eq, time_mul, time_inv, ha, sa, zero_add,
      one_mul, ← sub_eq_add_neg, sub_eq_iff_eq_add]
  rw [integral_map (by fun_prop) cf.aestronglyMeasurable,
    ← slice_score, ← slice_score, ← i]
  exact (H.lift a b hp hq (by rw [sa,mul_one])
    (by rw [mul_right_comm,inv_mul_cancel₀ (scale_pos b).ne',one_mul])
    (((slice_test t cf hf).mono (subset_univ _)).finite_allowed ..) x y).symm

lemma ker_right (hp : 0 < p) (hq : 0 < q) (x y : G)
    (v : D) (hv : time v = 0) (ev : Q v = 1) (t : ℝ) :
    ((K.S p q x y).restrict (slice t)).map (fun u => u*v) =
      (K.S p q x y).restrict (slice t) := by
  simpa [scale,hv,ev] using (H.slide hp hq x y 1 v⁻¹ time_one t).symm

variable (X : UDual G)

private lemma frame (hp : 0 < p) (hq : 0 < q) (x y : G) (ht : t ∈ range (time : D → ℝ)) :
    moment Q X t (K.S p q x y) =
      X.ρ x⁻¹ * moment Q X 0 (K.S p (Real.exp t * q) 1 1) * X.ρ y := by
  obtain ⟨e,he⟩ := ht
  obtain ⟨a,ha,ea⟩ := H.addr ⟨1,time_one⟩ x⁻¹
  obtain ⟨b,hb,eb⟩ := H.addr (t := -t) ⟨e⁻¹,by simp [he]⟩ y⁻¹
  have c := (continuous_ρ X).comp Q.continuous
  unfold moment
  rw [H.slide hp hq x y a b ha,hb,ea,eb,
    show (scale b)⁻¹ = Real.exp t by simp [scale,hb,Real.exp_neg],
    add_neg_cancel,mul_inv_cancel,mul_inv_cancel,integral_map]
  · let L := ((LinearMap.mulRight ℝ (X.ρ y)).comp
      (LinearMap.mulLeft ℝ (X.ρ x⁻¹))).toContinuousLinearMap
    simp only [map_mul,map_inv,ea,eb,inv_inv]
    exact L.integral_comp_comm
      (int_slice (H.slice_fin hp (mul_pos (Real.exp_pos _) hq) 1 1 0) c)
  · fun_prop
  · exact c.aestronglyMeasurable

lemma reveal [RowPW G] (hp : 0 < p) (hq : 0 < q) (x y : G)
    (ht : t ∈ range (time : D → ℝ)) :
    moment Q X t (K.S p q x y) =
      K.amp Q X p (Real.exp t * q) • X.ρ (x⁻¹ * y) := by
  rw [H.frame X hp hq x y ht,map_mul]
  unfold amp
  have pos := mul_pos (Real.exp_pos t) hq
  obtain ⟨c,hc⟩ := RowPW.schur X (moment Q X 0 (K.S p (Real.exp t*q) 1 1)) (by
    intro g
    have e := H.frame X hp pos g g ⟨1,time_one⟩
    have eq : K.S p (Real.exp t*q) g g = K.S p (Real.exp t*q) 1 1 := by simpa using H.gauge hp pos g 1 1
    rw [Real.exp_zero,one_mul,eq] at e
    conv_rhs => rw [e,← mul_assoc,← mul_assoc,← map_mul,mul_inv_cancel,map_one,one_mul])
  rw [hc,mul_smul_comm,mul_one,smul_mul_assoc,tr_smul_one]

lemma show_zero [RowPW G] (hp : 0 < p) (hq : 0 < q) (x y : G) :
    moment Q X 0 (K.S p q x y) = K.amp Q X p q • X.ρ (x⁻¹ * y) := by
  simpa using H.reveal X hp hq x y ⟨1,time_one⟩

lemma flip (hp : 0 < p) (hq : 0 < q) (x y : G) :
    (K.S p q x y).restrict (slice 0) =
      ((K.S q p y x).restrict (slice 0)).map (·⁻¹) := by
  have := H.finite hp hq x y 0
  have := H.finite hq hp y x 0
  apply ext_fin
  intro f cf hf
  have i : checkTest ((slice 0).indicator f) = (slice 0).indicator (fun u => f u⁻¹) := by
    classical
    ext u
    by_cases h : time u = 0 <;> simp [checkTest,slice,indicator,h,scale]
  rw [integral_map (by fun_prop) cf.aestronglyMeasurable,
    ← slice_score, ← slice_score, ← i]
  exact H.check hp hq (((slice_test 0 cf hf).mono (subset_univ _)).finite_allowed ..) x y

lemma flip_amp [RowPW G] (hp : 0 < p) (hq : 0 < q) :
    K.amp Q X p q = star (K.amp Q X q p) := by
  have e : moment Q X 0 (K.S p q 1 1) = star (moment Q X 0 (K.S q p 1 1)) := by
    unfold moment
    let L : X.Mat →ₗ[ℝ] X.Mat :=
      ⟨⟨star, star_add⟩, fun _ _ => by simp⟩
    rw [H.flip hp hq 1 1, integral_map]
    · simp only [map_inv,ρ_inv]
      exact L.toContinuousLinearMap.integral_comp_comm
        (int_slice (H.slice_fin hq hp 1 1 0) ((continuous_ρ X).comp Q.continuous))
    · fun_prop
    · exact ((continuous_ρ X).comp Q.continuous).aestronglyMeasurable
  rw [H.show_zero X hp hq,H.show_zero X hq hp,inv_one,one_mul,map_one,star_smul,star_one] at e
  exact scalar_inj X e

variable [RowPW G]

omit H [AtPrime D] in
private lemma detect (c : ℂ)
    (h : ∀ l : X.Mat →ₗ[ℝ] ℝ, row X (fun x => l (c • X.ρ x⁻¹)) = 0) : c = 0 := by
  apply scalar_inj X
  rw [zero_smul]
  apply dual_ext
  intro l
  let k x := l (c • X.ρ x⁻¹)
  have ck : Continuous k := l.continuous_of_finiteDimensional.comp
    ((continuous_const (y := c)).smul ((continuous_ρ X).comp continuous_inv))
  have e : (Haar G).cen (fun x => k x • (c • X.ρ x⁻¹)) = 0 := by
    calc
      _ = (Haar G).cen (fun x => c • star (k x • X.ρ x)) :=
        Mean.cen_congr _ fun x => by rw [ρ_inv, star_smul, star_trivial (k x), smul_comm]
      _ = _ := by
        rw [Mean.cen_smul, Mean.cen_star]
        change c • star (row X k) = 0
        have z : row X k = 0 := h l
        rw [z, star_zero, smul_zero]
  have v := congrArg l e
  simp only [Mean.dual_cen, map_smul, map_zero, smul_eq_mul] at v
  have w := (full_haar G).eq_zero (ck.mul ck) (fun _ => mul_self_nonneg _) v.le 1
  simpa [k] using w

omit H [AtPrime D] [RowPW G] in
private lemma row_sub (f g : G → ℝ) :
    row X (fun x => f x - g x) = row X f - row X g := by
  simp only [row,sub_smul,Mean.cen_sub]

lemma transfer (ht : t ∈ range (time : D → ℝ))
    (hp : 0 < p) (hq : 0 < q) {r s : ℝ} (hr : 0 < r) (hs : 0 < s)
    (c : ℝ)
    (e : ∀ f : D → ℝ, NTest (slice t) f → K.coeff X p q f = c • K.coeff X r s f) :
    K.amp Q X p (Real.exp t*q) = c • K.amp Q X r (Real.exp t*s) := by
  rw [← sub_eq_zero]
  apply detect X
  intro l
  obtain ⟨f,g,hf,hg,w⟩ := moment_test Q X t l
  have eq a b (ha : 0 < a) (hb : 0 < b) :
      row X (fun x => l (K.amp Q X a (Real.exp t*b) • X.ρ x⁻¹)) =
        K.coeff X a b f - K.coeff X a b g := by
    rw [coeff,coeff, ← row_sub]
    exact congrArg (row X) (funext fun x => by
      have h := w _ (H.slice_fin ha hb x 1 t)
      rw [H.reveal X ha hb _ _ ht, mul_one] at h
      unfold score
      exact h)
  simp only [sub_smul,map_sub,smul_assoc,map_smul,smul_eq_mul]
  rw [row_sub,row_smul,eq _ _ hp hq,eq _ _ hr hs,e _ hf,e _ hg,smul_sub,sub_self]

lemma witness (ht : t ∈ range (time : D → ℝ))
    (hp : 0 < p) (hq : 0 < q) (h : K.amp Q X p (Real.exp t*q) ≠ 0) :
    ∃ f, NTest (slice t) f ∧ K.coeff X p q f ≠ 0 := by
  by_contra! z
  exact h ((H.transfer X ht hp hq hp hq 0 (fun f hf => by rw [zero_smul,z f hf])).trans
    (zero_smul ..))

omit H [RowPW G] in
lemma right_slice (hp : 0 < p) (hq : 0 < q) (le : p ≤ Real.exp t * q)
    {f : D → ℝ} (hf : NTest (slice t) f) :
    Right p q f :=
  ⟨hp, hq, ((hf.mono (subset_univ _)).finite_allowed ..), fun a ha => by
    have h : time a = t := hf.support ha
    rwa [LocalLaw.scale,h]⟩

lemma visible (h : K.amp Q X 1 1 ≠ 0) : K.Active X := by
  obtain ⟨f,hf,v⟩ := H.witness X ⟨1,time_one⟩ zero_lt_one zero_lt_one (by simpa)
  exact ⟨1,1,f,right_slice zero_lt_one zero_lt_one (by simp) hf,v⟩

lemma amp_right (hp : 0 < p) (hq : 0 < q) (le : p ≤ q) :
    K.amp Q X p q =
      (p * Real.exp (-d X * (Real.log q - Real.log p))) • K.amp Q X 1 1 := by
  let t := Real.log q - Real.log p
  have ht : 0 ≤ t := sub_nonneg.mpr (Real.log_le_log hp le)
  have e : Real.exp t * p = q := by simp [t,Real.exp_sub,hp.ne',Real.exp_log hp,Real.exp_log hq]
  have v f (hf : NTest (slice 0) f) :
      K.coeff X p q f = (p * Real.exp (-d X*t)) • K.coeff X 1 1 f := by
    have a := H.scale_coeff X zero_lt_one zero_lt_one
      (right_slice zero_lt_one zero_lt_one (by simp) hf).test hp
    rw [mul_one] at a
    rw [← e, H.decay X (right_slice hp hp (by simp) hf) ht, a, smul_smul, mul_comm]
  simpa only [t, Real.exp_zero,one_mul] using H.transfer X ⟨1,time_one⟩ hp hq zero_lt_one zero_lt_one _ v

lemma amp_left (hp : 0 < p) (hq : 0 < q) (le : q ≤ p) :
    K.amp Q X p q =
      (q * Real.exp (-d X * (Real.log p - Real.log q))) • K.amp Q X 1 1 := by
  rw [H.flip_amp X hp hq,H.amp_right X hq hp le,star_smul,
    ← H.flip_amp X zero_lt_one zero_lt_one, star_trivial]

lemma amp_ne (hp : 0 < p) (hq : 0 < q) :
    K.amp Q X p q ≠ 0 ↔ K.amp Q X 1 1 ≠ 0 := by
  rcases le_total p q with h|h
  · rw [H.amp_right X hp hq h]
    simp [hp.ne']
  rw [H.amp_left X hp hq h]
  simp [hq.ne']

end Prime

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Kernel
