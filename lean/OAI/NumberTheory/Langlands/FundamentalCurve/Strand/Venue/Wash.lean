module
public import OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue.Bathtub

/-! Integrated bathtub bounds. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
open ArithmeticIntersections Arith _root_.MeasureTheory Set
open scoped Ac ENNReal
variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level}

variable {D : Venue L}

open Filter

def soak (D : Venue L) (f : Gauge L.H) (M : L.H.C) :=
  ∫ x, D.mixing f M x ∂eta L

def fareAt (D : Venue L) (M : L.H.C) (p : L.Pt → ℝ) :=
  ∫ x, D.trace x M (p x) ∂eta L

lemma stitch_fare (D : Venue L) (f : Gauge L.H) (p) :
    D.stitch f p = D.fareAt f.U.quot p / f.B.rank :=
  integral_div ..

variable [SlopeTensor B.R] {M : L.H.C} {A : L.H.Bundle} {m : Mor A.obj M} {p : L.Pt → ℝ}

lemma trace_limit_le (D : Venue L) (e : m.Epic) (x) {s} (hs : 0 ≤ s) :
    D.trace x M s ≤ A.rank * s := by
  have k := ((D.eye x).trace_sub_bounds ((realizer L).c M) le_rfl hs).2
  rw [(D.eye x).trace_of_nonpos _ le_rfl, sub_zero, sub_zero] at k
  exact k.trans (mul_le_mul_of_nonneg_right (D.slope_limit e x 0) hs)

lemma Heights.trace_integrable (P : D.Heights) (M) (hp : InCone (eta L) p) :
    Integrable (fun x => D.trace x M (p x)) (eta L) := by
  obtain ⟨Y,m,b,e⟩ := L.H.cover' M
  have : IsBundle Y := ⟨b⟩
  refine (hp.integrable.const_mul (Bundle.of Y).rank).mono'
    ((P.continuous_trace _).measurable.comp_aemeasurable
      (aemeasurable_id.prodMk hp.integrable.aemeasurable)).aestronglyMeasurable ?_
  refine .of_forall fun x => ?_
  simpa [Real.norm_eq_abs,abs_of_nonneg (D.trace_nonneg ..)] using
    D.trace_limit_le (A := Bundle.of Y) e x (hp.nonneg x)

namespace Budgeted
variable (P : D.Budgeted)
include P

omit [SlopeTensor B.R] in
lemma soak_le_bill (f : Gauge L.H) (M) : D.soak f M ≤ f.bill M := by
  unfold soak mixing
  rw [integral_div]
  exact div_le_div_of_nonneg_right (P.real_cap _) f.pos.le

omit [SlopeTensor B.R] in
lemma mixing_int (f : Gauge L.H) (M) : Integrable (D.mixing f M) (eta L) :=
  (P.integrable _).div_const _

lemma fare_lower (f : Gauge L.H) (e : m.Epic) (hp : InCone (eta L) p) :
    D.fareAt M p - A.rank * ((∫ x, p x ∂eta L) - D.stitch f p) ≤ D.soak f M := by
  have i := P.trace_integrable M hp
  have j := P.thread_integrable f hp
  rw [fareAt,stitch, ← integral_sub hp.integrable j, ← integral_const_mul,
    ← integral_sub i ((hp.integrable.sub' j).const_mul _)]
  exact integral_mono_ae (i.sub ((hp.integrable.sub j).const_mul _)) (P.mixing_int f M)
    ((P.mixing_lower e f).mono fun x h => h _ (hp.nonneg x))

lemma soak_depth (f : Gauge L.H) (M) :
    D.soak f M ≤ D.fareAt M (D.depth f) := by
  have p := P.depth_cone f
  exact integral_mono_ae (P.mixing_int f M) (P.trace_integrable M p)
    ((P.mixing_upper f M).mono fun x h => by simpa using h _ (p.nonneg x))

lemma fare_upper (f : Gauge L.H) (e : m.Epic) (hp : InCone (eta L) p) :
    D.soak f M ≤ D.fareAt M p +
      A.rank * ((∫ x, D.depth f x ∂eta L) - D.stitch f p) := by
  have i := P.trace_integrable M hp
  have j := P.thread_integrable f hp
  have d := (P.depth_cone f).integrable
  rw [fareAt,stitch, ← integral_sub d j, ← integral_const_mul,
    ← integral_add i ((d.sub' j).const_mul _)]
  refine integral_mono_ae (P.mixing_int f M) (i.add ((d.sub j).const_mul _)) ?_
  filter_upwards [P.mixing_upper f M,P.thread_depth f] with x h k
  refine (h _ (hp.nonneg x)).trans (add_le_add le_rfl ?_)
  exact (mul_le_mul_of_nonneg_left
    (sub_le_sub le_rfl (D.thread_le f x (hp.nonneg x))) (P.nonneg ..)).trans
      (mul_le_mul_of_nonneg_right (D.slope_limit e x _) (sub_nonneg.mpr (k _)))

lemma delta_fray (f g : Gauge L.H) (hp : InCone (eta L) p) :
    f.delta g ≤ D.fray f p + D.fray g p := by
  have k := (P.fare_lower g (A := f.B) f.U.short.epic hp).trans (P.soak_le_bill g _)
  have h : D.stitch f p - ((∫ x, p x ∂eta L) - D.stitch g p) ≤ f.pair g := by
    rw [stitch_fare,f.pair_bill,le_div_iff₀' f.pos,mul_sub,mul_div_cancel₀ _ f.pos.ne']
    exact k
  rw [f.delta_mass,fray,fray]
  linarith only [h]

end Budgeted

namespace Solid
variable (P : D.Solid)
include P

omit [SlopeTensor B.R] in
lemma bill_soak (f : Gauge L.H) (M) [IsTorsion M] :
    f.bill M = D.soak f M := by
  unfold soak mixing
  rw [integral_div,P.real_exact]
  rfl

lemma fray_delta (f g : Gauge L.H) :
    D.fray f (D.depth g) ≤ f.delta g := by
  have h : f.pair g ≤ D.stitch f (D.depth g) := by
    rw [f.pair_bill,P.bill_soak,stitch_fare]
    exact div_le_div_of_nonneg_right (P.soak_depth ..) f.pos.le
  rw [fray,f.delta_mass]
  linarith only [h,P.depth_le g]

lemma depth_delta (f g : Gauge L.H) :
    rollGap (eta L) (D.depth f) (D.depth g) ≤ f.delta g :=
  (P.fray_depth f (P.depth_cone g)).trans (P.fray_delta f g)

lemma approx_delta (f g : Gauge L.H) {p q : L.Pt → ℝ}
    (hp : InCone (eta L) p) (hq : InCone (eta L) q) :
    |f.delta g - rollGap (eta L) p q| ≤ D.fray f p + D.fray g q := by
  rw [abs_sub_le_iff]
  constructor
  · linarith [P.delta_fray f g hp,P.fray_lip g hp hq]
  · have hf := P.depth_cone f
    have hg := P.depth_cone g
    linarith [rollGap_triangle hp hf hq,rollGap_triangle hf hg hq,
      P.depth_delta f g,P.fray_depth f hp,P.fray_depth g hq,rollGap_comm (eta L) p (D.depth f)]

end Solid
end OAI.NumberTheory.Langlands.FundamentalCurve.Strand.Venue
