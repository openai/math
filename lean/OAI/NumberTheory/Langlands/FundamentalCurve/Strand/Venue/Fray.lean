module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.RollGap
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Thread
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Solid
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Divisors

/-! Cost beyond hitting a profile. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter

def stitch (D : Venue L) (f : Gauge L.H) (p : L.Pt → ℝ) :=
  ∫ x, D.thread f x (p x) ∂eta L

def fray (D : Venue L) (f : Gauge L.H) (p : L.Pt → ℝ) :=
  f.mass + (∫ x, p x ∂eta L) - 2 * D.stitch f p

namespace Budgeted
variable (P : D.Budgeted) {p q : L.Pt → ℝ}

include P

lemma thread_depth (f : Gauge L.H) : ∀ᵐ x ∂eta L, ∀ s, D.thread f x s ≤ D.depth f x := by
  filter_upwards [P.ae_finite f.U.quot] with x hx
  intro s
  exact div_le_div_of_nonneg_right ((ENNReal.ofReal_le_iff_le_toReal hx).mp (D.trace_le ..)) f.pos.le

lemma depth_cone (f : Gauge L.H) : InCone (eta L) (D.depth f) :=
  ⟨fun _ => div_nonneg ENNReal.toReal_nonneg f.pos.le, (P.integrable _).div_const _⟩

lemma depth_le (f : Gauge L.H) : (∫ x, D.depth f x ∂eta L) ≤ f.mass := by
  unfold depth
  rw [integral_div]
  exact div_le_div_of_nonneg_right (P.real_cap _) f.pos.le

lemma thread_integrable (f : Gauge L.H) (hp : InCone (eta L) p) :
    Integrable (fun x => D.thread f x (p x)) (eta L) := by
  refine (P.depth_cone f).integrable.mono' ?_ ?_
  · exact (((P.continuous_trace _).div_const _).measurable.comp_aemeasurable
      (aemeasurable_id.prodMk hp.integrable.aemeasurable)).aestronglyMeasurable
  · filter_upwards [P.thread_depth f] with x hx
    simpa only [Real.norm_eq_abs, abs_of_nonneg (D.thread_nonneg ..)] using hx (p x)

lemma stitch_depth (f : Gauge L.H) (hp : InCone (eta L) p) :
    D.stitch f p ≤ ∫ x, D.depth f x ∂eta L :=
  integral_mono_ae (P.thread_integrable f hp) (P.depth_cone f).integrable
    ((P.thread_depth f).mono fun _ h => h _)

lemma stitch_mass (f : Gauge L.H) (hp : InCone (eta L) p) :
    D.stitch f p ≤ f.mass := (P.stitch_depth f hp).trans (P.depth_le f)

variable [SlopeTensor B.R]

lemma stitch_le (f : Gauge L.H) (hp : InCone (eta L) p) :
    D.stitch f p ≤ ∫ x, p x ∂eta L :=
  integral_mono (P.thread_integrable f hp) hp.integrable fun x => D.thread_le f x (hp.nonneg x)

lemma fray_nonneg (f : Gauge L.H) (hp : InCone (eta L) p) :
    0 ≤ D.fray f p := by
  unfold fray
  linarith [P.stitch_mass f hp,P.stitch_le f hp]

lemma fray_mass (f : Gauge L.H) (hp : InCone (eta L) p) :
    |f.mass - ∫ x, p x ∂eta L| ≤ D.fray f p := by
  rw [abs_le,fray]
  constructor <;> linarith [P.stitch_mass f hp,P.stitch_le f hp]

lemma fray_depth (f : Gauge L.H) (hp : InCone (eta L) p) :
    rollGap (eta L) (D.depth f) p ≤ D.fray f p := by
  have d := (P.depth_cone f).integrable
  have t := P.thread_integrable f hp
  unfold fray stitch
  refine le_trans ?_ (sub_le_sub (add_le_add (P.depth_le f) le_rfl) le_rfl)
  rw [← integral_add' d hp.integrable, ← integral_const_mul,
    ← integral_sub (d.add hp.integrable) (t.const_mul 2)]
  refine integral_mono_ae (d.sub hp.integrable).abs
    ((d.add hp.integrable).sub (t.const_mul 2)) ?_
  filter_upwards [P.thread_depth f] with x hx
  simp only [Pi.add_apply,abs_le]
  constructor <;> linarith [hx (p x),D.thread_le f x (hp.nonneg x)]

lemma fray_lip (f : Gauge L.H) (hp : InCone (eta L) p) (hq : InCone (eta L) q) :
    D.fray f p ≤ D.fray f q + rollGap (eta L) p q := by
  have i := P.thread_integrable f hp
  have j := P.thread_integrable f hq
  have h : (∫ x, p x ∂eta L) - (∫ x, q x ∂eta L)
      - 2 * (D.stitch f p - D.stitch f q) ≤ rollGap (eta L) p q := by
    rw [stitch,stitch,← integral_sub hp.integrable hq.integrable, ← integral_sub i j,
      ← integral_const_mul,
      ← integral_sub (hp.integrable.sub' hq.integrable) ((i.sub' j).const_mul 2)]
    refine integral_mono ((hp.integrable.sub hq.integrable).sub ((i.sub j).const_mul 2))
      (hp.integrable.sub hq.integrable).abs ?_
    intro x
    simp only
    rcases le_total (p x) (q x) with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [D.thread_lip f x (hp.nonneg x) h]
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [D.thread_mono f x h]
  unfold fray
  linarith

lemma fray_product (f g : Gauge L.H) (hp : InCone (eta L) p) (hq : InCone (eta L) q) :
    D.fray (f.product g) (p + q) ≤ D.fray f p + D.fray g q := by
  have h : D.stitch f p + D.stitch g q ≤ D.stitch (f.product g) (p + q) := by
    rw [stitch,stitch,← integral_add (P.thread_integrable f hp) (P.thread_integrable g hq)]
    exact integral_mono ((P.thread_integrable f hp).add (P.thread_integrable g hq))
      (P.thread_integrable _ (hp.add hq)) fun x => D.thread_product f g x (hp.nonneg x) (hq.nonneg x)
  rw [fray,integral_add' hp.integrable hq.integrable,Gauge.mass_product,fray,fray]
  linarith

end Budgeted
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
