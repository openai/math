module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Pulse
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Depth
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.SlotsSamples
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.SampleMeasure

/-!
# Echo germs

The kernel resolves points; near-identity responses occur at positive return
density, giving exact near-identity germs. Use these to clear marker incidences.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose

open ArithmeticIntersections
open scoped Ac

open scoped ENNReal

namespace Pulse

variable {R : Arith} {P : PrimePlaces R}
variable {M V : Type} [MeasurableSpace M] [MetricSpace M]
  [NormedAddCommGroup V] [InnerProductSpace ℂ V]
  {L : ℝ}
variable {c : Pulse P M V L} (v : c.Valid)

/-- Response on prime-evaluation pairs. -/
def tone (c : Pulse P M V L) (q : PPoint P) : ℂ := c.ρ q.1 q.2

/-- The integer probe horizon base for echo germs. -/
def base (c : Pulse P M V L) : Ultrafilter ℝ := c.q.innerU.map Int.cast

/-- Echo germ condition: base on probe horizon, response converges to one. -/
structure Echo (c : Pulse P M V L) (γ : ReturnGerm P) : Prop where
  base : γ.base = c.base
  tone : Tendsto (fun i => c.tone i.2) γ.filter (𝓝 1)

namespace Valid

open MeasureTheory.Langlands

include v

theorem prob : IsProbabilityMeasure c.σ := (v.valid 0).prob

theorem nonempty : Nonempty M :=
  letI := v.prob
  nonempty_of_isProbabilityMeasure c.σ

theorem positive : c.σ.IsOpenPosMeasure := by
  constructor
  rintro s hs ⟨x,hx⟩
  have h : x ∈ c.σ.support := v.support.symm ▸ mem_univ _
  exact ((Measure.mem_support_iff_forall _).mp h s (hs.mem_nhds hx)).ne'

theorem continuousK : Continuous (fun xy : M × M => c.K xy.1 xy.2) :=
  (v.continuous.comp continuous_fst).inner (v.continuous.comp continuous_snd)

theorem K_eq_one (x y) : c.K x y = 1 ↔ x = y :=
  (inner_eq_one_iff_of_norm_eq_one (v.norm x) (v.norm y)).trans v.injective.eq_iff

theorem separateK {F G : Set M} (hF : IsCompact F) (hG : IsCompact G)
    (disj : Disjoint F G) :
    ∀ᶠ z in 𝓝 (1 : ℂ), ∀ x ∈ F, ∀ y ∈ G, c.K x y ≠ z := by
  let E := (fun xy : M × M => c.K xy.1 xy.2) '' (F ×ˢ G)
  have hc : IsClosed E := ((hF.prod hG).image v.continuousK).isClosed
  have hn : 1 ∉ E := by
    rintro ⟨⟨x,y⟩, ⟨hx,hy⟩, h⟩
    cases (v.K_eq_one x y).mp h
    exact disjoint_left.mp disj hx hy
  filter_upwards [hc.isOpen_compl.mem_nhds hn] with z hz x hx y hy e
  exact hz ⟨(x,y), ⟨hx,hy⟩, e⟩

theorem base_large : c.base.toFilter ≤ atTop :=
  tendsto_intCast_atTop_atTop.mono_left v.probe.large

variable [CompactSpace M] [BorelSpace M]

theorem law_eq_map : c.law = (c.σ.prod c.σ).map (fun xy => c.K xy.1 xy.2) :=
  letI := v.prob
  c.law_eq_map v.continuousK

theorem law_prob : IsProbabilityMeasure c.law := by
  rw [v.law_eq_map]
  let := v.prob
  infer_instance

theorem integral_pos {f : ℂ → ℝ} (hf : Continuous f) (hn : 0 ≤ f) (hp : 0 < f 1) :
    0 < ∫ z, f z ∂c.law := by
  have := v.prob
  have := v.positive
  obtain ⟨x⟩ := v.nonempty
  rw [v.law_eq_map, integral_map v.continuousK.measurable.aemeasurable
    hf.aestronglyMeasurable]
  have cont := hf.comp v.continuousK
  exact integral_pos_of_integrable_nonneg_nonzero (x := (x,x)) cont
    (cont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))
    (fun _ => hn _) ((v.K_eq_one x x).mpr rfl ▸ hp.ne')

omit v [MetricSpace M] [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompactSpace M] [BorelSpace M] in
private theorem lower {a b : ℝ} (n : ℤ) (s : Set (PPoint P))
    {f : ℂ → ℝ} (hb : ∀ z, f z ∈ Icc 0 1)
    (h : ∀ p ∈ primesIn c.U a b n, ∀ e, f (c.ρ p e) ≠ 0 → ⟨p,e⟩ ∈ s) :
    ENNReal.ofReal (∑ p ∈ primesIn c.U a b n,
      weightP p * ∫ e, f (c.ρ p e) ∂(P.place p).law) ≤ pBeta P s := by
  let T := toMeasurable (pBeta P) s
  have hT : MeasurableSet T := measurableSet_toMeasurable ..
  rw [← measure_toMeasurable s, ENNReal.ofReal_sum_of_nonneg
    (fun p _ => mul_nonneg (weightP_pos p).le (integral_nonneg fun e => (hb _).1))]
  change _ ≤ pBeta P T
  rw [pBeta, Measure.sum_apply _ hT]
  refine le_trans (Finset.sum_le_sum ?_) (ENNReal.sum_le_tsum _)
  intro p hp
  have m : Measurable (Sigma.mk p : PEval P p → PPoint P) := measurable_sigmaMk p
  rw [ENNReal.ofReal_mul (weightP_pos p).le, Measure.smul_apply,
    Measure.map_apply m hT, smul_eq_mul]
  apply mul_le_mul_right
  let D : Set ((P.place p).Eval) := {e | (⟨p,e⟩ : PPoint P) ∈ T}
  change _ ≤ (P.place p).law D
  refine (ENNReal.ofReal_le_ofReal (q := (P.place p).law.real D) ?_).trans ENNReal.ofReal_toReal_le
  have hD : MeasurableSet D := m hT
  rw [← integral_indicator_one hD]
  refine integral_mono_of_nonneg (Eventually.of_forall fun e => (hb _).1)
    ((integrable_const (1:ℝ)).indicator hD) (Eventually.of_forall fun e => ?_)
  by_cases he : e ∈ D
  · rw [indicator_of_mem he]
    exact (hb _).2
  rw [indicator_of_notMem he]
  by_contra! hpos
  exact he (subset_toMeasurable _ _ (h p hp e hpos.ne'))

private theorem frequent (t : ℝ) (s : Set (ℝ × ℂ)) (hs : s ∈ 𝓝 (t,1)) :
    ∃ᶠ i in inMeasureFilter c.base (fun _ => pBeta P),
      True ∧ (pTime i, c.tone i.2) ∈ s := by
  obtain ⟨I,hI,W,hW,box⟩ := mem_nhds_prod_iff.mp hs
  obtain ⟨a,b,⟨hat,htb⟩,hI⟩ := mem_nhds_iff_exists_Ioo_subset.mp hI
  obtain ⟨W',sub,op,hW'⟩ := mem_nhds_iff.mp hW
  obtain ⟨f,hf,h1,hb⟩ := exists_continuous_zero_one_of_isClosed op.isClosed_compl
    isClosed_singleton (disjoint_singleton_right.mpr (show 1 ∉ W'ᶜ from fun h => h hW'))
  have hp := v.integral_pos f.continuous (fun z => (hb z).1)
    (by rw [h1 (mem_singleton _)]; exact zero_lt_one)
  have hab := hat.trans htb
  have lim := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (v.iid a b hab f f.continuous ⟨1,fun z => (abs_of_nonneg (hb z).1).trans_le (hb z).2⟩)
  rw [inMeasureFilter.frequently_iff]
  intro h
  have z := h.comp (show Tendsto ((↑) : ℤ → ℝ) c.q.innerU.toFilter c.base from le_rfl)
  refine (ENNReal.ofReal_pos.mpr (mul_pos (sub_pos.mpr hab) hp)).not_ge
    (le_of_tendsto_of_tendsto' lim z ?_)
  intro n
  refine lower n _ hb ?_
  intro p hh e ne
  refine ⟨trivial, box ⟨hI (((mem_primesIn ..).mp hh).2), sub ?_⟩⟩
  exact by_contra fun h => ne (hf h)

theorem echo (t : ℝ) : ∃ γ : ReturnGerm P, c.Echo γ ∧ γ.time = t := by
  obtain ⟨u,hu,good,_,lim⟩ := inMeasureFilter.exists_ultra (v.frequent t)
  have h : Tendsto Prod.fst u.toFilter atTop := by
    change (u.map Prod.fst).toFilter ≤ _
    rw [hu]
    exact v.base_large
  exact ⟨⟨u,h,t,(continuous_fst.tendsto _).comp lim,good⟩,
    ⟨hu,(continuous_snd.tendsto _).comp lim⟩, rfl⟩

end Valid
end Pulse
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose
