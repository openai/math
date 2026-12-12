module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatGluingTests
import OAI.Analysis.SubmeanProbes
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# From compact tests to distributional comparison
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

open scoped Laplacian

lemma Clears.test_here {K} (hk : IsCompact K)
    {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {D d} (h : Clears K l D d)
    {φ : ℝ → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry φ) (univ ×ˢ K))
    {y : ι → ℝ} {x : ℝ} (ht : Tendsto y l (𝓝 x)) :
    Tendsto (fun i => reading K (D i) (φ (y i))) l (𝓝 (reading K d (φ x))) := by
  obtain ⟨P,hp,hx⟩ := exists_compact_mem_nhds x
  exact h.test_param hk hp (hc.mono (prod_mono (subset_univ _) (Subset.refl _)))
    (mem_of_mem_nhds hx) (tendsto_nhdsWithin_iff.mpr ⟨ht,ht hx⟩)

lemma rightSlopeBound_integral {f g : ℝ → ℝ}
    (hf : ContinuousOn f (Ici 0)) (hg : ContinuousOn g (Ici 0))
    (fl : ∀ t ≥ 0, Flame f t (g t)) {a b} (ha : 0 ≤ a) (hab : a ≤ b) :
    f b - f a ≤ ∫ t in a..b, g t := by
  let u (t : ℝ) := g (max t 0)
  have hu : Continuous u := hg.comp_continuous (by fun_prop) (fun t => le_max_right t 0)
  have hsub : Icc a b ⊆ Ici 0 := fun _ ht => ha.trans ht.1
  rw [intervalIntegral.integral_congr (g := u) (fun t ht =>
    show g t = g (max t 0) by rw [max_eq_left (show 0 ≤ t from hsub (by
      rwa [uIcc_of_le hab] at ht))])]
  let B (t) := (∫ s in a..t, u s) + f a
  have d (t) : HasDerivAt B (u t) t :=
    (intervalIntegral.integral_hasDerivAt_right (hu.intervalIntegrable a t)
      hu.stronglyMeasurable.stronglyMeasurableAtFilter hu.continuousAt).add_const _
  rw [sub_le_iff_le_add]
  refine image_le_of_liminf_slope_right_le_deriv_boundary (B := B) (B' := u) (hf.mono hsub)
    (by simp [B]) (fun t _ => (d t).continuousAt.continuousWithinAt)
    (fun t _ => (d t).hasDerivWithinAt) ?_ ⟨hab,le_rfl⟩
  intro t ht c hc
  have h : 0 ≤ t := ha.trans ht.1
  obtain ⟨r,hr,hrc⟩ := exists_between (show g t < c from by simpa [u,max_eq_left h] using hc)
  apply Eventually.frequently
  filter_upwards [fl t h r hr, self_mem_nhdsWithin] with s hs hs'
  rw [slope_def_field, div_lt_iff₀ (sub_pos.mpr hs'), mul_comm]
  exact hs.trans_lt (mul_lt_mul_of_pos_left hrc (sub_pos.mpr hs'))

lemma clock_kernel {φ : ℝ → ℂ → ℝ}
    (hc : ContDiff ℝ 2 (Function.uncurry φ)) :
    let ψ (t) (z) := deriv (fun s => φ s z) t
    Continuous (Function.uncurry ψ) ∧
    ∀ t, ∃ k : ℝ → ℂ → ℝ, Continuous (Function.uncurry k) ∧ k t = ψ t ∧
      ∀ s z, φ s z - φ t z = (s-t) * k s z := by
  intro ψ
  let f := Function.uncurry φ
  have h (t z) : HasDerivAt (fun s => φ s z) (fderiv ℝ f (t,z) (1,0)) t :=
    show HasDerivAt (f ∘ fun x => (x,z)) _ t from
    (hc.differentiable (by decide) (t,z)).hasFDerivAt.comp_hasDerivAt t
      ((hasDerivAt_id' t).prodMk (hasDerivAt_const t z))
  have e (t z) : ψ t z = fderiv ℝ f (t,z) (1,0) := (h t z).deriv
  have c : Continuous (Function.uncurry ψ) :=
    ((hc.continuous_fderiv (by decide)).clm_apply continuous_const).congr
      (fun _ => (e ..).symm)
  refine ⟨c,fun t => ⟨fun s z => ∫ r in (0:ℝ)..1, ψ (t+r*(s-t)) z, ?_, ?_, ?_⟩⟩
  · exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
      (f := fun (p : ℝ × ℂ) (r : ℝ) => ψ (t+r*(p.1-t)) p.2)
      (c.comp (f := fun p : (ℝ × ℂ) × ℝ => (t+p.2*(p.1.1-t),p.1.2)) (by fun_prop))
      continuous_const
  · funext z; simp
  · intro s z
    have hd (r : ℝ) :
        HasDerivAt (fun x => φ (t+x*(s-t)) z) (ψ (t+r*(s-t)) z * (s-t)) r := by
      rw [e]
      refine (h _ z).comp r (show HasDerivAt (fun x => t+x*(s-t)) (s-t) r from ?_)
      simpa using ((hasDerivAt_id' r).mul_const (s-t)).const_add t
    have cc : Continuous (fun r => ψ (t+r*(s-t)) z * (s-t)) :=
      (c.comp (f := fun r : ℝ => (t+r*(s-t),z)) (by fun_prop)).mul continuous_const
    rw [mul_comm, ← intervalIntegral.integral_mul_const,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun r _ => hd r) (cc.intervalIntegrable _ _)]
    simp

section
variable {K : Set ℂ} (hk : IsCompact K) {D : ℝ → ℂ → ℝ} {w : ℂ → ℝ}
    (hw : ContinuousOn w K) (hg : WeakStepBounds K w D)
include hk

lemma read_out {s : Set ℂ} (hs : K ⊆ s) {d φ : ℂ → ℝ} (hd : IntegrableOn d K)
    (hc : ContinuousOn φ K) (ho : ∀ z ∉ K, φ z = 0) :
    IntegrableOn (fun z => d z * φ z) s ∧ reading s d φ = reading K d φ := by
  constructor
  · exact ((integrableOn_iff_integrable_of_support_subset
      (fun z hz => by_contra fun hn => hz (by simp [ho z hn]))).mp (ride hk hd hc)).integrableOn
  · exact (read_all _ (fun z hz => ho z (fun h => hz (hs h)))).trans (read_all _ ho).symm

include hg

lemma read_path {φ : ℝ → ℂ → ℝ} (hc : ContinuousOn (Function.uncurry φ) (univ ×ˢ K)) :
    ContinuousOn (fun t => reading K (D t) (φ t)) (Ici 0) :=
  fun t ht => (hg.path t ht).test_here hk hc (tendsto_id.mono_left nhdsWithin_le_nhds)

include hw

lemma burn_moving {φ : ℝ → ℂ → ℝ} (hc : ContDiff ℝ 2 (Function.uncurry φ))
    (hf : ∀ t, Torch K (φ t)) (t : ℝ) (ht : 0 ≤ t) :
    Flame (fun s => reading K (D s) (φ s * w)) t (reading K (D t) (rhs w φ t)) := by
  obtain ⟨k,ck,kt,hk'⟩ := (clock_kernel hc).2 t
  let a s := reading K (D s) (φ t * w)
  let b s := reading K (D s) (k s * w)
  have cb (s) : ContinuousOn (k s * w) K :=
    ((ck.comp (continuous_const.prodMk continuous_id)).continuousOn).mul hw
  have hb : Flame (fun s => (s-t) * b s) t (b t) := by
    have c : ContinuousOn b (Ici 0) :=
      read_path hk hg (φ := fun s => k s * w)
        (ck.continuousOn.mul (hw.comp continuousOn_snd (fun _ hz => hz.2)))
    intro r hr
    have bc : Tendsto b (𝓝[>] t) (𝓝 (b t)) :=
      (c t ht).mono_of_mem_nhdsWithin (by
        filter_upwards [self_mem_nhdsWithin] with s hs using ht.trans (le_of_lt hs))
    filter_upwards [bc.eventually (gt_mem_nhds hr), self_mem_nhdsWithin] with s h hs
    rw [sub_self, zero_mul, sub_zero]
    exact mul_le_mul_of_nonneg_left (le_of_lt h) (sub_nonneg.mpr (le_of_lt hs))
  refine Flame.sum (f := a) (hg.test _ (hf t) t ht) hb ?_ ?_
  · intro s hs
    have r {g} := reads hk (g := g) (hg.path s (ht.trans hs)).base
    exact Reads.congr hk.measurableSet (r ((hf s).cont.continuousOn.mul hw))
      ((r ((hf t).cont.continuousOn.mul hw)).add ((r (cb s)).mul (s-t))) fun z _ => by
        simp only [Pi.mul_apply]
        rw [sub_eq_iff_eq_add.mp (hk' s z)]
        ring
  · rw [show rhs w φ t = Δ (φ t) + (k t * w) from by rw [kt]; rfl]
    exact read_add hk (hg.path t ht).base (hf t).lap_cont.continuousOn (cb t)

end

lemma slice_cont {f : ℝ → ℂ → ℝ} {K : Set ℂ}
    (hc : ContinuousOn (Function.uncurry f) (univ ×ˢ K)) (t : ℝ) :
    ContinuousOn (f t) K :=
  show ContinuousOn (Function.uncurry f ∘ fun z => (t,z)) K from
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hz => ⟨trivial,hz⟩)

lemma quench {s : Set ℂ} {D : ℝ → ℂ → ℝ} {w : ℂ → ℝ} (hw : ContinuousOn w s)
    (hg : ∀ K, K ⊆ s → IsCompact K → WeakStepBounds K w D) :
    Subcaloric s w D where
  slice := by intro _ hK hk _ ht; exact ((hg _ hK hk).path _ ht).base
  trace := by intro _ hK hk _ ht; exact ((hg _ hK hk).path _ ht).tends
  test := by
    intro a b ha hab φ hc K hK hk ho hn
    have eq (t) : Torch K (φ t) :=
      ⟨hc.comp ((contDiff_const (c := t)).prodMk contDiff_id), fun z => ho t z, hn t⟩
    have c := hw.mono hK
    have g := hg K hK hk
    have cl : Continuous (fun p : ℝ × ℂ => Δ (φ p.1) p.2) :=
      continuous_iff_continuousAt.mpr fun _ =>
        OAI.Analysis.continuousAt_partial_laplacian hc.contDiffAt
    have cw : ContinuousOn (fun p : ℝ × ℂ => w p.2) (univ ×ˢ K) :=
      c.comp continuousOn_snd (fun _ hz => hz.2)
    have cr : ContinuousOn (Function.uncurry (rhs w φ)) (univ ×ˢ K) :=
      cl.continuousOn.add ((clock_kernel hc).1.continuousOn.mul cw)
    have out (t z) (hz : z ∉ K) : rhs w φ t z = 0 := by
      simp [rhs, (eq t).lap_out hk hz, fun r => ho r z hz]
    have left (t : ℝ) (ht : 0 ≤ t) := read_out hk hK (φ := φ t * w) (g.path _ ht).base
      ((eq t).cont.continuousOn.mul c) (fun z hz => by simp [ho t z hz])
    have right (t : ℝ) (ht : 0 ≤ t) := read_out hk hK (g.path _ ht).base (φ := rhs w φ t)
      (slice_cont cr t) (out t)
    have A := read_path hk g (φ := fun t => φ t * w) (hc.continuous.continuousOn.mul cw)
    have B := read_path hk g cr
    have sub : uIcc a b ⊆ Ici 0 := by
      rw [uIcc_of_le hab]
      exact fun _ ht => ha.trans ht.1
    have Z : ContinuousOn (fun t => reading s (D t) (rhs w φ t)) (uIcc a b) :=
      (B.mono sub).congr (fun t ht => (right _ (sub ht)).2)
    refine ⟨fun t ht => ⟨(left _ (ha.trans ht.1)).1, (right _ (ha.trans ht.1)).1⟩,
      Z.intervalIntegrable, ?_⟩
    change reading s (D b) (φ b * w) - reading s (D a) (φ a * w) ≤ _
    rw [(left _ (ha.trans hab)).2, (left _ ha).2]
    exact (rightSlopeBound_integral A B (burn_moving hk c g hc eq) ha hab).trans_eq
      (intervalIntegral.integral_congr (fun _ ht => (right _ (sub ht)).2.symm))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
