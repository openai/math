module

public import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.Normed.Module.WeakDual

/-!
# Energy and height-vector densities

An elementary L² Radon–Nikodým argument. A Hilbert-space-valued charge
with a local energy bound has a Bochner density in L² with the same
bound. We need no separability of the Hilbert space.
-/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Spec

open Filter MeasureTheory Set
open scoped Topology InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H]

lemma exists_weak_ultralimit {ι : Type*} (U : Ultrafilter ι) (f : ι → H)
    {M : ℝ} (hf : ∀ᶠ i in U, ‖f i‖ ≤ M) :
    ∃ h, ∀ x, Tendsto (fun i => ⟪x, f i⟫_ℝ) U (𝓝 ⟪x, h⟫_ℝ) := by
  let e := InnerProductSpace.toDual ℝ H
  let g (i) := StrongDual.toWeakDual (e (f i))
  have hb : WeakDual.toStrongDual ⁻¹' Metric.closedBall (0 : StrongDual ℝ H) M ∈ U.map g := by
    rw [Ultrafilter.mem_map]
    refine hf.mono fun i hi => ?_
    change dist (e (f i)) 0 ≤ M
    simpa
  obtain ⟨x, _, hx⟩ := isCompact_iff_ultrafilter_le_nhds'.mp
    (WeakDual.isCompact_closedBall _ _) _ hb
  obtain ⟨h, hh⟩ := e.surjective (WeakDual.toStrongDual x)
  refine ⟨h, fun y => ?_⟩
  simp_rw [← real_inner_comm y]
  change Tendsto (fun i => e (f i) y) U (𝓝 (e h y))
  rw [hh]
  exact ((WeakDual.eval_continuous y).tendsto x).comp (show Tendsto g U (𝓝 x) from hx)

omit [InnerProductSpace ℝ H] [CompleteSpace H] in
lemma integrable_sq {X : Type*} [MeasurableSpace X] {μ : Measure X} {f : X → H}
    (hf : MemLp f 2 μ) : Integrable (fun x => ‖f x‖ ^ 2) μ :=
  MemLp.integrable_norm_pow (by simpa using hf) (by decide)

variable {X : Type*} [MeasurableSpace X]

structure EnergyBound (μ : Measure X) (v : Set X → H) (p : Set X → ℝ) : Prop where
  v_union {s t} : MeasurableSet s → MeasurableSet t → Disjoint s t → v (s ∪ t) = v s + v t
  p_union {s t} : MeasurableSet s → MeasurableSet t → Disjoint s t → p (s ∪ t) = p s + p t
  nonneg {s} : MeasurableSet s → 0 ≤ p s
  bound {s} : MeasurableSet s → ‖v s‖ ^ 2 ≤ μ.real s * p s

namespace EnergyBound

private def Good (μ : Measure X) (v : Set X → H) (p : Set X → ℝ) (f : X → H) (s : Set X) :=
  (∫ x in s, f x ∂μ) = v s ∧ (∫ x in s, ‖f x‖ ^ 2 ∂μ) ≤ p s

variable {μ : Measure X} {v : Set X → H} {p : Set X → ℝ}

omit [CompleteSpace H] in
private lemma Good.congr_ae {s} {f g : X → H} (h : Good μ v p f s) (hs : MeasurableSet s)
    (e : ∀ᵐ x ∂μ, x ∈ s → g x = f x) : Good μ v p g s := by
  refine ⟨(setIntegral_congr_ae hs e).trans h.1, le_of_eq_of_le ?_ h.2⟩
  exact setIntegral_congr_ae hs (e.mono fun x hx hs => by rw [hx hs])

variable [IsFiniteMeasure μ] (B : EnergyBound μ v p)
include B

omit [CompleteSpace H] in
private lemma good_union {s t} {f : X → H} (hf : MemLp f 2 μ)
    (hs : MeasurableSet s) (ht : MeasurableSet t) (disj : Disjoint s t)
    (fs : Good μ v p f s) (ft : Good μ v p f t) : Good μ v p f (s ∪ t) := by
  have i := hf.integrable (by norm_num)
  have j := integrable_sq hf
  constructor
  · rw [setIntegral_union disj ht i.integrableOn i.integrableOn, B.v_union hs ht disj, fs.1, ft.1]
  · rw [setIntegral_union disj ht j.integrableOn j.integrableOn, B.p_union hs ht disj]
    exact add_le_add fs.2 ft.2

omit [IsFiniteMeasure μ] in
private lemma good_single {s} (hs : MeasurableSet s) :
    Good μ v p (fun _ => (μ.real s)⁻¹ • v s) s := by
  unfold Good
  rw [setIntegral_const, setIntegral_const, smul_eq_mul (α := ℝ)]
  have h := B.bound hs
  rcases eq_or_lt_of_le (show 0 ≤ μ.real s from measureReal_nonneg) with hμ | hμ
  · rw [← hμ, zero_mul] at h
    have : v s = 0 := norm_eq_zero.mp (by nlinarith)
    simp [this, B.nonneg hs]
  · refine ⟨smul_inv_smul₀ hμ.ne' _, ?_⟩
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hμ)]
    field_simp
    exact h

private lemma good_finite (q : Finset {s : Set X // MeasurableSet s}) {s} (hs : MeasurableSet s) :
    ∃ f, MemLp f 2 μ ∧ Good μ v p f s ∧ ∀ a ∈ q, Good μ v p f (s ∩ a.1) := by
  classical
  induction q using Finset.induction generalizing s with
  | empty =>
    exact ⟨_, memLp_const _, B.good_single hs, by simp⟩
  | @insert a q _ ih =>
    have hl := hs.inter a.2
    have hr := hs.inter a.2.compl
    obtain ⟨f, fi, fs, fq⟩ := ih hl
    obtain ⟨g, gi, gs, gq⟩ := ih hr
    let h := a.1.piecewise f g
    have hi : MemLp h 2 μ := MemLp.piecewise a.2 (fi.restrict _) (gi.restrict _)
    have hv := fs.congr_ae (g := h) hl (.of_forall fun _ hx => ite_eq_left hx.2)
    refine ⟨h, hi, ?_, ?_⟩
    · have e : (s ∩ a.1) ∪ (s ∩ a.1ᶜ) = s := by grind
      rw [← e]
      exact B.good_union hi hl hr (by grind) hv
        (gs.congr_ae hr (.of_forall fun _ hx => ite_eq_right hx.2))
    intro b hb
    rcases Finset.mem_insert.mp hb with rfl | hb
    · exact hv
    have e : (s ∩ a.1 ∩ b.1) ∪ (s ∩ a.1ᶜ ∩ b.1) = s ∩ b.1 := by grind
    rw [← e]
    exact B.good_union hi (hl.inter b.2) (hr.inter b.2) (by grind)
      ((fq b hb).congr_ae (hl.inter b.2) (.of_forall fun _ hx => ite_eq_left hx.1.2))
      ((gq b hb).congr_ae (hr.inter b.2) (.of_forall fun _ hx => ite_eq_right hx.1.2))

omit B in
private lemma good_limit {ι : Type*} {l : Filter ι} [l.NeBot]
    {g : ι → Lp H 2 μ} {f : Lp H 2 μ}
    (hf : ∀ x, Tendsto (fun i => ⟪x, g i⟫_ℝ) l (𝓝 ⟪x, f⟫_ℝ))
    {s} (hs : MeasurableSet s) (h : ∀ᶠ i in l, Good μ v p (g i) s) :
    Good μ v p f s := by
  constructor
  · refine ext_inner_left ℝ fun x => ?_
    specialize hf (indicatorConstLp 2 hs (measure_ne_top μ s) x)
    simp_rw [L2.inner_indicatorConstLp_eq_inner_setIntegral] at hf
    exact tendsto_nhds_unique hf (tendsto_const_nhds.congr'
      (h.mono fun i hi => by rw [← hi.1]))
  · have k := (Lp.memLp f).indicator hs
    have eq (z : Lp H 2 μ) :
        ⟪k.toLp _, z⟫_ℝ = ∫ x in s, ⟪f x, z x⟫_ℝ ∂μ := by
      rw [L2.inner_def, ← integral_indicator hs]
      refine integral_congr_ae ?_
      filter_upwards [k.coeFn_toLp] with x hx
      rw [hx]
      by_cases hx : x ∈ s <;> simp [hx]
    have hz := hf (k.toLp _)
    simp_rw [eq] at hz
    simp_rw [real_inner_self_eq_norm_sq] at hz
    let t := ∫ x in s, ‖f x‖ ^ 2 ∂μ
    change t ≤ _
    rw [show t = 2 * t - t by ring]
    refine le_of_tendsto ((hz.const_mul 2).sub_const t) ?_
    filter_upwards [h] with i hi
    have j := ((L2.integrable_inner (𝕜 := ℝ) f (g i)).const_mul 2).integrableOn (s := s)
    have j' := (integrable_sq (Lp.memLp f)).integrableOn (s := s)
    apply le_trans _ hi.2
    unfold t
    rw [← integral_const_mul, ← integral_sub j j']
    refine integral_mono (j.sub j') ((integrable_sq (Lp.memLp (g i))).integrableOn) fun x => ?_
    have h := sq_nonneg ‖f x - g i x‖
    rw [norm_sub_sq_real] at h
    dsimp
    linarith

/-- A charge obeying the local energy bound has an L² density obeying the
same local bound. Countable additivity of `p` is not needed here. -/
theorem density :
    ∃ f, MemLp f 2 μ ∧ ∀ s, MeasurableSet s →
      (∫ x in s, f x ∂μ) = v s ∧ (∫ x in s, ‖f x‖ ^ 2 ∂μ) ≤ p s := by
  classical
  let U := Ultrafilter.of (atTop (α := Finset {s : Set X // MeasurableSet s}))
  choose f hi _hg hg using fun q => B.good_finite q MeasurableSet.univ
  let g q := (hi q).toLp _
  have h {s} (hs : MeasurableSet s) : ∀ᶠ q in U, Good μ v p (g q) s := by
    apply Ultrafilter.of_le
    let a : {s : Set X // MeasurableSet s} := ⟨s, hs⟩
    filter_upwards [eventually_ge_atTop ({a} : Finset _)] with q hq
    have ha := hg q a (hq (Finset.mem_singleton_self a))
    rw [univ_inter] at ha
    exact ha.congr_ae hs ((hi q).coeFn_toLp.mono fun _ hx _ => hx)
  obtain ⟨x, hx⟩ := exists_weak_ultralimit U g (M := Real.sqrt (p univ)) (by
    filter_upwards [h MeasurableSet.univ] with q hq
    apply Real.le_sqrt_of_sq_le
    rw [← real_inner_self_eq_norm_sq, L2.inner_def]
    simpa [real_inner_self_eq_norm_sq] using hq.2)
  exact ⟨_, Lp.memLp x, fun _ hs => good_limit hx hs (h hs)⟩

end EnergyBound
end OAI.NumberTheory.Langlands.FundamentalCurve.Spec
