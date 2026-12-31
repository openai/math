module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Costs
import Mathlib.Analysis.Convex.Continuous
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.Rademacher

/-!
Convex smooth points.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Set
open scoped Topology

open MeasureTheory

section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {U : Set E} {f g : E → ℝ}

lemma touch_diff (hf : ConvexOn ℝ U f) (h : ∀ y ∈ U, f y ≤ g y) {x}
    (hx : U ∈ 𝓝 x) (hg : DifferentiableAt ℝ g x) (he : f x = g x) :
    DifferentiableAt ℝ f x := by
  obtain ⟨d,hd⟩ := hg
  refine ⟨d, ?_⟩
  rw [hasFDerivAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff] at hd ⊢
  intro ε hε
  have t : Tendsto (fun v => x+v) (𝓝 0) (𝓝 x) := by
    simpa using (show Continuous (fun v => x+v) by fun_prop).tendsto 0
  have tu : ∀ᶠ v in 𝓝 0, x+v ∈ U ∧ f (x+v) - f x - d v ≤ ε * ‖v‖ := by
    filter_upwards [t.eventually (show ∀ᶠ y in 𝓝 x, y ∈ U from hx), hd hε] with v hv le
    rw [Real.norm_eq_abs, abs_le] at le
    exact ⟨hv, by linarith [h _ hv]⟩
  have tn : Tendsto (fun v : E => -v) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0:E)
  filter_upwards [tu, tn.eventually tu] with v hp hn
  rw [Real.norm_eq_abs, abs_le]
  refine ⟨?_, hp.2⟩
  have r : 0 ≤ (1/2:ℝ) := by norm_num
  have m := hf.2 hp.1 hn.1 r r (by norm_num)
  rw [show (1/2:ℝ) • (x+v) + (1/2:ℝ) • (x + -v) = x by module,
    smul_eq_mul, smul_eq_mul] at m
  rw [map_neg, norm_neg] at hn
  linarith [hn.2]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

lemma ae_diff (hU : IsOpen U) (hf : ConvexOn ℝ U f) (μ : Measure E) [μ.IsAddHaarMeasure] :
    ∀ᵐ x ∂μ, x ∈ U → DifferentiableAt ℝ f x := by
  have loc : ∀ x ∈ U, ∃ W ∈ 𝓝[U] x, ∀ᵐ y ∂μ, y ∈ W → DifferentiableAt ℝ f y := by
    intro x hx
    obtain ⟨C,t,ht,lip⟩ := hf.locallyLipschitzOn hU hx
    rw [hU.nhdsWithin_eq hx] at ht
    refine ⟨interior t, nhdsWithin_le_nhds (interior_mem_nhds.mpr ht), ?_⟩
    filter_upwards [lip.ae_differentiableWithinAt_of_mem (μ := μ)] with y hy
    exact fun h => (hy (interior_subset h)).differentiableAt (mem_interior_iff_mem_nhds.mp h)
  choose! W Wn Wd using loc
  obtain ⟨s,hs,c,sub⟩ := TopologicalSpace.countable_cover_nhdsWithin Wn
  have : ∀ᵐ x ∂μ, ∀ y ∈ s, x ∈ W y → DifferentiableAt ℝ f x :=
    (ae_ball_iff c).mpr fun _ hy => Wd _ (hs hy)
  filter_upwards [this] with x h hx
  obtain ⟨y,hy,hw⟩ := mem_iUnion₂.mp (sub hx)
  exact h y hy hw
end

open Crystal

variable {ι : Type} {α : Type*} [Lattice α] [Ranked α] [OrderBot α]
  {K : Set (ι → ℝ)} {D : (ι → ℝ) → ℝ → α}
  {z : ι → ℝ} {b c : ℝ}

def pressure (D : (ι → ℝ) → ℝ → α) (p : (ι → ℝ) × ℝ) := gap (D p.1 p.2) ⊥

variable [Fintype ι]

structure Center (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) (z : ι → ℝ) (b : ℝ) : Prop where
  depth : z ∈ K
  pos : 0 < b
  smooth : DifferentiableAt ℝ (pressure D) (z,b)

def regularSet (K : Set (ι → ℝ)) (D : (ι → ℝ) → ℝ → α) : Set ((ι → ℝ) × ℝ) :=
  {p | Center K D p.1 p.2 ∧ ∀ w, ∃ b > w, Center K D p.1 b}

variable [Lowers α] (k : GoodCone K) (q : Outline K D)
include k q

omit [Fintype ι] in
lemma pressure_cvx : ConvexOn ℝ (K ×ˢ univ) (pressure D) :=
  q.convex_gap k.convex _

lemma center_touch (p : SoftCap K D c) (hz : z ∈ K) (hb : 0 < b)
    (h : gap (D z b) ⊥ = c * simplexCall z b) : Center K D z b :=
  ⟨hz, hb, touch_diff (pressure_cvx k q)
    (g := fun x : (ι → ℝ) × ℝ => c * simplexCall x.1 x.2) (fun _ hx => cap_le p q.toDeclines hx.1 _)
    ((k.isOpen.prod isOpen_univ).mem_nhds ⟨hz,trivial⟩)
    ((call_diff (k.pos hz) hb).const_mul c) h⟩

lemma regular_dense : K ×ˢ Ioi 0 ⊆ closure (regularSet K D) := by
  let μ := (volume : Measure (ι → ℝ)).prod (volume : Measure ℝ)
  have ae := ae_diff (k.isOpen.prod isOpen_univ) (pressure_cvx k q) μ
  have h : ∀ᵐ x ∂μ, x ∈ K ×ˢ Ioi 0 → x ∈ regularSet K D := by
    filter_upwards [ae, Measure.quasiMeasurePreserving_fst.ae (Measure.ae_ae_of_ae_prod ae)]
      with x hx hz xmem
    refine ⟨⟨xmem.1, xmem.2, hx ⟨xmem.1,trivial⟩⟩, fun w => ?_⟩
    obtain ⟨b,hb,g⟩ := (Measure.dense_of_ae hz).inter_open_nonempty
      (Ioi (max w 0)) isOpen_Ioi nonempty_Ioi
    exact ⟨b, (max_lt_iff.mp hb).1, xmem.1, (max_lt_iff.mp hb).2, g ⟨xmem.1,trivial⟩⟩
  intro x hx
  apply mem_closure_iff_frequently.mpr
  have f := mem_closure_iff_frequently.mp (Measure.dense_of_ae h x)
  exact (f.and_eventually (show ∀ᶠ y in 𝓝 x, y ∈ K ×ˢ Ioi 0 from
    (k.isOpen.prod isOpen_Ioi).mem_nhds hx)).mono fun _ hy => hy.1 hy.2

lemma soft_of_regular
    (h : ∀ p ∈ regularSet K D, TailLE (D p.1 p.2) ⊥ (c * simplexVol p.1 p.2)) :
    SoftCap K D c := by
  intro z hz b
  rcases le_or_gt b 0 with hb | hb
  · rw [simplexVol_of_nonpos _ hb, mul_zero]
    exact tail_free q.toDeclines hz hb
  rw [tail_cost q.toDeclines hz]
  intro u hu
  let l := 𝓝[regularSet K D] (z,b)
  have : l.NeBot := mem_closure_iff_nhdsWithin_neBot.mp (regular_dense k q ⟨hz,hb⟩)
  have t : Tendsto (fun p => p) l (𝓝 (z,b)) := nhdsWithin_le_nhds
  let := Ranked.metricSpace α
  have e : ∀ᶠ p in l, p ∈ regularSet K D := self_mem_nhdsWithin
  have m : ∀ᶠ p in l, p.1 ∈ K := e.mono fun _ hp => hp.1.depth
  have v := (vol_tendsto (k.pos hz) hb).tendsto.comp t
  apply le_of_tendsto_of_tendsto
    ((tends_gap (tends_depth (region k) q hz m t.fst_nhds t.snd_nhds) tendsto_const_nhds).sub
      (tends_gap (tends_depth (region k) q hz m t.fst_nhds tendsto_const_nhds) tendsto_const_nhds))
    ((t.snd_nhds.sub_const u).mul (v.const_mul c))
  filter_upwards [e, t.snd_nhds.eventually_const_lt hu] with p hp lo
  exact (tail_cost q.toDeclines hp.1.depth).mp (h p hp) u lo

end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
