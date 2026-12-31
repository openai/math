module

public import OAI.NumberTheory.Langlands.Compress
import OAI.NumberTheory.Langlands.PairInd
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import OAI.NumberTheory.Langlands.RankedScoreGrid

/-!
# Pair support

Extract a first variation inequality from call contraction at a calibrated point.
-/

open MeasureTheory Filter Topology
namespace OAI.NumberTheory.Langlands

open Probability.Langlands

variable {L M : Type} [CompleteLattice L] [Ranked L] [CutOK L]
  [CompleteLattice M] [Ranked M] [CutOK M]
  {D : Degree L} {E : Degree M}
  {f g : Score L}

private lemma cp {Ω : Type} [Preorder Ω] [MeasurableSpace Ω] {G : Grid Ω L} {x : Ω → ℝ}
    (r : G.Realizes f x) (a : ℝ) :
    callPayoff f.law a = ∫ w, max (x w - a) 0 ∂G.law := by
  rw [callPayoff, r.law, integral_map r.meas.aemeasurable]
  exact (measurable_id.sub_const a).max measurable_const |>.aestronglyMeasurable

private lemma cp_lim (hf : f.Bounded) (hg : g.Bounded) :
    Tendsto (fun t : ℝ => callPayoff ((g.scale (t^2)) + f).law t -
      callPayoff (g.scale (t^2)).law t)
      atTop (𝓝 (f.pair (.ind (g.gt 0)))) := by
  have x := g.realizes_fst f
  have y := g.realizes_snd f
  have s : UpperEvent {p : ℝ × ℝ | 0 < p.1} := (.preimage (.Ioi 0) x.meas x.mono)
  rw [← x.cut_gt, y.pair ((g.pairGrid f).realizes_ind s)]
  have iy := y.l1_iff.mp hf.l2.l1
  have ix := x.l1_iff.mp hg.l2.l1
  let a (t : ℝ) (p : ℝ × ℝ) := max (t ^ 2 * p.1 + p.2 - t) 0
  let b (t : ℝ) (p : ℝ × ℝ) := max (t ^ 2 * p.1 - t) 0
  have ia (t) : Integrable (a t) (g.pairGrid f).law :=
    (((ix.const_mul _).add iy).sub (integrable_const _)).sup (integrable_const _)
  have ib (t) : Integrable (b t) (g.pairGrid f).law :=
    ((ix.const_mul _).sub (integrable_const _)).sup (integrable_const _)
  refine (tendsto_integral_filter_of_dominated_convergence _
    (Eventually.of_forall (fun t => ((ia t).sub (ib t)).aestronglyMeasurable)) ?_ iy.norm ?_).congr' ?_
  · refine Eventually.of_forall fun t => Eventually.of_forall fun p => ?_
    simp only [Pi.sub_apply, a, b, Real.norm_eq_abs]
    grind
  · refine Eventually.of_forall fun p => tendsto_const_nhds.congr' ?_
    by_cases h : 0 < p.1
    · filter_upwards [eventually_ge_atTop (2 / p.1), eventually_ge_atTop |p.2|] with t ht ht'
      have hh := (div_le_iff₀ h).mp ht
      have ht0 : 0 ≤ t := (abs_nonneg _).trans ht'
      have h1 : 0 ≤ t ^ 2 * p.1 + p.2 - t := by nlinarith [neg_le_abs p.2]
      have h2 : 0 ≤ t ^ 2 * p.1 - t := by nlinarith
      simp [h, a, b, max_eq_left h1, max_eq_left h2]
    · filter_upwards [eventually_ge_atTop |p.2|] with t ht
      have := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg t) (not_lt.mp h)
      have h1 : t ^ 2 * p.1 + p.2 - t ≤ 0 := by linarith [le_abs_self p.2]
      have h2 : t ^ 2 * p.1 - t ≤ 0 := by linarith [abs_nonneg p.2]
      simp [h, a, b, max_eq_right h1, max_eq_right h2]
  · refine Eventually.of_forall fun t => ?_
    dsimp only
    rw [cp ((x.scale (sq_nonneg t)).add y), cp (x.scale (sq_nonneg t))]
    exact integral_sub (ia _) (ib _)

private lemma cp_mono (hf : f.Bounded) (hg : g.Bounded) (h : f ≤ g) (t : ℝ) :
    callPayoff f.law t ≤ callPayoff g.law t := by
  have x := f.realizes_fst g
  have y := f.realizes_snd g
  rw [cp x, cp y]
  apply integral_mono_ae
  · exact ((x.l1_iff.mp hf.l2.l1).sub (integrable_const _)).sup (integrable_const _)
  · exact ((y.l1_iff.mp hg.l2.l1).sub (integrable_const _)).sup (integrable_const _)
  · filter_upwards [(x.le_iff y).mp h] with p hp
    exact max_le_max (by gcongr) le_rfl

private lemma add_bd (hf : f.Bounded) (hg : g.Bounded) : (f + g).Bounded := by
  obtain ⟨a,b,h⟩ := hf
  obtain ⟨c,d,h'⟩ := hg
  refine ⟨a+c,b+d,?_⟩
  have x := f.realizes_fst g
  have y := f.realizes_snd g
  apply ((x.add y).inRange_iff _ _).mpr
  filter_upwards [(x.inRange_iff _ _).mp h, (y.inRange_iff _ _).mp h'] with p hp hp'
  exact ⟨add_le_add hp.1 hp'.1, add_le_add hp.2 hp'.2⟩

public lemma Compress.bounded (C : Compress D E) (hf : f.Bounded) : (C.S f).Bounded :=
  let ⟨_,_,h⟩ := hf
  ⟨_,_,C.inRange h⟩

/-- Extract pairing against the positive support of any recognized score. -/
public lemma Compress.pair_support (C : Compress D E) (hf : f.Bounded) (hg : C.Rec g) :
    (C.S f).pair (.ind ((C.S g).gt 0)) ≤ f.pair (.ind (g.gt 0)) := by
  have gbd := C.rec_bounded hg
  refine le_of_tendsto_of_tendsto'
    (cp_lim (C.bounded hf) (C.bounded gbd)) (cp_lim hf gbd) fun t => ?_
  have gr := C.rec_scale hg (t^2)
  have gb := C.rec_bounded gr
  rw [← C.scale gbd, C.law gr]
  exact sub_le_sub
    ((cp_mono (add_bd (C.bounded gb) (C.bounded hf)) (C.bounded (add_bd gb hf))
       (C.add_le gb hf) t).trans (C.call (add_bd gb hf) t))
    le_rfl

/-- Trial upper bound at any recognized support. -/
public lemma Compress.cap_support (C : Compress D E) (hf : f.Bounded) (hg : C.Rec g)
    (t : ℝ) :
    (C.S f ⊓ .constant t).mean ≤ f.pair (.ind (g.gt 0)) + (rk (⊤ : L) - rk (g.gt 0)) * t := by
  have r : rk ((C.S g).gt 0) = rk (g.gt 0) := by
    rw [← Score.law_real_Ioi, C.law hg, Score.law_real_Ioi]
  refine le_trans ?_ (add_le_add (C.pair_support hf hg) le_rfl)
  let G := (C.S g).pairGrid (C.S f)
  have x := (C.S g).realizes_fst (C.S f)
  have y := (C.S g).realizes_snd (C.S f)
  have iy := y.integrable (C.bounded hf).l2.l1
  have s : UpperEvent {p : ℝ × ℝ | 0 < p.1} := (.preimage (.Ioi 0) x.meas x.mono)
  rw [← r, ← C.mass, (y.inf (G.realizes_constant t)).mean, ← x.cut_gt,
    y.pair_ind s, Grid.rk_cut _ s, ← G.total, ← measureReal_compl s.meas]
  have im := iy.inf (integrable_const t)
  refine le_trans ((integral_add_compl s.meas im).symm).le ?_
  rw [← smul_eq_mul, ← setIntegral_const]
  exact add_le_add (integral_mono im.restrict iy.restrict fun _ => min_le_left ..)
    (integral_mono im.restrict (integrable_const _) fun _ => min_le_right ..)

/-- If the complement of the recognized support can be chosen
within a high plateau, replace this part of its contribution by the cap. -/
public lemma Compress.cap_plateau (C : Compress D E) (hf : f.Bounded) (hg : C.Rec g)
    {u : L} (hu : IsCompl u (g.gt 0)) {N : ℝ} (h : u ≤ f.ge N) (t : ℝ) :
    (C.S f ⊓ .constant t).mean ≤ f.mean + rk u * (t - N) := by
  have r : rk u = rk (⊤ : L) - rk (g.gt 0) := by
    apply eq_sub_of_add_eq
    rw [← rk_sup_add_rk_inf, hu.inf_eq_bot, hu.sup_eq_top, rk_bot, add_zero]
  refine (C.cap_support hf hg t).trans ?_
  rw [mul_sub, ← r]
  suffices f.pair (.ind (g.gt 0)) + rk u * N ≤ f.mean by linarith
  have x := g.realizes_fst f
  have y := g.realizes_snd f
  have s : UpperEvent {p : ℝ × ℝ | 0 < p.1} := (.preimage (.Ioi 0) x.meas x.mono)
  have iy := y.integrable hf.l2.l1
  rw [r, ← x.cut_gt, y.pair_ind s, Grid.rk_cut _ s, ← (g.pairGrid f).total,
    ← measureReal_compl s.meas, ← smul_eq_mul, ← setIntegral_const, y.mean,
    ← integral_add_compl s.meas iy]
  apply add_le_add le_rfl
  apply integral_mono_ae (integrable_const _) iy.restrict
  rw [EventuallyLE, ae_restrict_iff' s.meas.compl]
  have : {p : ℝ × ℝ | N ≤ p.2} ∪ {p | 0 < p.1} ∈ ae (g.pairGrid f).law := by
    rw [mem_ae_iff, ← measureReal_eq_zero_iff, measureReal_compl (((y.event_ge N).union s).meas),
      ← Grid.rk_cut _ ((y.event_ge N).union s), Grid.cut_union _ (y.event_ge N) s, x.cut_gt,
      y.cut_ge]
    rw [top_unique ((ge_of_eq hu.sup_eq_top).trans (sup_le_sup_right h _)),
      Grid.total, sub_self]
  filter_upwards [this] with p hp hc
  exact hp.resolve_right hc
