module

public import OAI.NumberTheory.Langlands.LMS.Pool
public import OAI.NumberTheory.Langlands.BTMetric
import Mathlib.MeasureTheory.Integral.Prod

/-!
# BT metric on the aggregation

Integrating the calls: joint a.e. measurability by continuity in strike.
Tonelli/Fubini then gives the metric formula. We include a version not
requiring a priori sample square integrability (also used for sections).
-/

public section

namespace OAI.NumberTheory.Langlands.LMS

open MeasureTheory Filter

open Set
noncomputable section

section AverageCurve

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

lemma aemeasurable_curve_eval {f : Ω → ℝ → ℝ} (hc : ∀ i, Continuous (f i))
    (hm : ∀ s, AEMeasurable (fun i => f i s) μ)
    {x : Ω → ℝ} (hx : AEMeasurable x μ) :
    AEMeasurable (fun i => f i (x i)) μ :=
  have hx' : Measurable (fun i : NullMeasurableSpace Ω μ => x i) := hx.nullMeasurable
  NullMeasurable.aemeasurable <|
    (measurable_uncurry_of_continuous_of_measurable
      (u := fun s (i : NullMeasurableSpace Ω μ) => f i s)
      hc (fun s => (hm s).nullMeasurable)).comp (hx'.prodMk measurable_id)

variable [SFinite μ]
  {C : Ac} [Tensor C] [Rows C] {L : Ω → LMS C} {A : Row C}
  {f g : (i : Ω) → L i A}

lemma integrate_avg_gap {a : ℝ → ℝ}
    (ha : ∀ t, Average μ (a t) (fun i => gap (f i) (shift (g i) t)))
    (hint : IntegrableOn a (Ioi 0) ∨ Integrable (fun i => dist (f i) (g i) ^ 2) μ) :
    IntegrableOn a (Ioi 0) ∧
    Average μ (2 * ∫ t in Ioi 0, a t) (fun i => sqGap (f i) (g i)) := by
  let w := volume.restrict (Ioi (0 : ℝ))
  let k (i : Ω) (t : ℝ) := gap (f i) (shift (g i) t)
  have kn (i) (t) : ‖k i t‖ = k i t := Real.norm_of_nonneg (gap_nonneg ..)
  have km : AEStronglyMeasurable (Function.uncurry k) (μ.prod w) := by
    apply AEMeasurable.aestronglyMeasurable
    refine aemeasurable_curve_eval (f := fun p => k p.1) (fun p => ?_)
      (fun s => (ha s).integrable.aemeasurable.comp_fst (ν := w)) measurable_snd.aemeasurable
    exact BTMetric.continuous_gap.comp (continuous_const.prodMk
      (BTMetric.continuous_shift.comp (continuous_const.prodMk continuous_id)))
  have e (t) : ∫ i, k i t ∂μ = a t := (ha t).integral_eq
  have ki : Integrable (Function.uncurry k) (μ.prod w) := by
    rcases hint with h | h
    · refine (integrable_prod_iff' km).mpr ⟨Eventually.of_forall (fun t => (ha t).integrable), ?_⟩
      simp only [Function.uncurry, kn, e]
      exact h
    · refine (integrable_prod_iff km).mpr
        ⟨Eventually.of_forall (fun i => integrableOn_gap_shift (f i) (g i) 0), ?_⟩
      simp only [Function.uncurry, kn]
      refine h.mono' km.integral_prod_right' (Eventually.of_forall fun i => ?_)
      change ‖∫ t, k i t ∂w‖ ≤ dist (f i) (g i) ^ 2
      rw [dist_eq_d₂]
      apply le_trans _ (sqGap_le_d₂_sq ..)
      change _ ≤ 2 * ∫ t, k i t ∂w
      have hn : 0 ≤ ∫ t, k i t ∂w := integral_nonneg fun _ => gap_nonneg ..
      rw [Real.norm_of_nonneg hn]
      exact le_mul_of_one_le_left hn (by norm_num)
  have avg : Average μ (∫ t, a t ∂w) (fun i => ∫ t, k i t ∂w) :=
    ⟨ki.integral_prod_left,
      (integral_integral_swap ki).trans (integral_congr_ae (Eventually.of_forall e))⟩
  exact ⟨ki.integral_prod_right.congr (Eventually.of_forall e), avg.const_mul 2⟩

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {x y : X}

lemma avg_sqGap
    (h : ∀ t, Average μ (gap x (shift y t)) (fun i => gap (f i) (shift (g i) t))) :
    Average μ (sqGap x y) (fun i => sqGap (f i) (g i)) :=
  (integrate_avg_gap h (Or.inl (integrableOn_gap_shift ..))).2

lemma avg_dist_sq_of_gap [MetricSpace X] [BTMetric X]
    (h : ∀ t, Average μ (gap x (shift y t)) (fun i => gap (f i) (shift (g i) t)))
    (h' : ∀ t, Average μ (gap y (shift x t)) (fun i => gap (g i) (shift (f i) t))) :
    Average μ (dist x y ^ 2) (fun i => dist (f i) (g i) ^ 2) := by
  simp only [BTMetric.dist_sq]
  exact (avg_sqGap h).add (avg_sqGap h')

end AverageCurve

namespace Pool.Pt

variable {C : Ac} [Tensor C] [Rows C] {Ω : Type*} [MeasurableSpace Ω]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {L : Ω → LMS C}
  {P : Pool μ L} {A B : Row C} {x y : P.Pt A} {z : P.Pt B}
  {f g : (i : Ω) → L i A} {k : (i : Ω) → L i B}

def translate (x : P.Pt A) (t : ℝ) := pack (P.shift x.mem t)

lemma Matches.translate (hx : Matches x f) (t : ℝ) :
    Matches (translate x t) (fun i => shift (f i) t) :=
  (matches_pack (P.shift x.mem t)).congr
    (Eventually.mono hx fun _ hi => congrArg (shift · t) hi)

lemma int_gap (x y : P.Pt A) :
    IntegrableOn (fun t => gap x (translate y t)) (Ici 0) := by
  rw [integrableOn_Ici_iff_integrableOn_Ioi]
  exact (integrate_avg_gap
    (fun t => x.matches_rep.avg_gap (y.matches_rep.translate t))
    (Or.inr (P.int_dist_sq x.mem y.mem))).1

instance : BT (P.Pt A) where
  mass := 1
  mass_nonneg := zero_le_one
  shift := translate
  shift_zero x := (x.matches_rep.translate 0).eq x.matches_rep fun _ => shift_zero _
  shift_shift x s t := ((x.matches_rep.translate s).translate t).eq
    (x.matches_rep.translate _) fun _ => shift_shift ..
  shift_mono {x y s t} h h' :=
    ((x.matches_rep.translate s).le (y.matches_rep.translate t)).mpr
      ((le_def.mp h).mono fun _ hi => shift_mono hi h')
  rk_shift x t := by
    apply (x.matches_rep.translate t).avg_rk.eq
      (x.matches_rep.avg_rk.add (Average.const _))
    refine Eventually.of_forall fun i => ?_
    simp only [rk_shift, mass]
  integrable_gap x y := int_gap y x

lemma Matches.shift (hx : Matches x f) (t : ℝ) :
    Matches (shift x t) (fun i => shift (f i) t) :=
  hx.translate t

instance : MetricSpace (P.Pt A) := BT.metricSpace _

instance : BTMetric (P.Pt A) := ⟨fun _ _ => rfl⟩

lemma Matches.avg_dist_sq (hx : Matches x f) (hy : Matches y g) :
    Average μ (dist x y ^ 2) (fun i => dist (f i) (g i) ^ 2) :=
  avg_dist_sq_of_gap (fun t => hx.avg_gap (hy.shift t)) (fun t => hy.avg_gap (hx.shift t))

lemma avg_dist_sq (x y : P.Pt A) :
    Average μ (dist x y ^ 2) (fun i => dist (x.rep i) (y.rep i) ^ 2) :=
  x.matches_rep.avg_dist_sq y.matches_rep

end Pool.Pt

end

end OAI.NumberTheory.Langlands.LMS
