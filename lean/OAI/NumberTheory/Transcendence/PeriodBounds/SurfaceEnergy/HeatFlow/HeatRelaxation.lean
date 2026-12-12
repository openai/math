module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatVariationalFlow
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldSpace
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalLowerBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination

/-!
# Relaxation
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

class Dry : Prop where
  finite
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
      [IsSurface S] [BorelSpace S]
      {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
      {X : Type u} [MetricSpace X] [WSpace X] [Space X]
      [CompleteSpace X] [DiskSpace X] [PureSpace X]
      {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
      {f : k.Plane → X} (hf : Admissible g ρ f) :
    B.bill p f univ < ∞

section

variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f h : k.Plane → X}

lemma relax_le_self (hf : Admissible g ρ f) :
    relax g B ρ f ≤ B.bill p f univ := by
  simpa using relax_le (B := B) (fun _ => hf)
    (by simp only [d₂_self]; exact tendsto_const_nhds : Tendsto (fun _ => d₂ g p f f) _ _)

private lemma near_of_relax_lt {v : ℝ≥0∞}
    (hv : relax g B ρ f < v) {δ : ℝ} (hδ : 0 < δ) :
    ∃ a, Admissible g ρ a ∧ d₂ g p a f < δ ∧ B.bill p a univ < v := by
  simp only [relax, iInf_lt_iff] at hv
  obtain ⟨a,ha,hd,hv⟩ := hv
  obtain ⟨n,hn,hd⟩ := ((frequently_lt_of_liminf_lt (h := hv)).and_eventually
    (hd.eventually (gt_mem_nhds hδ))).exists
  exact ⟨a n,ha n,hd,hn⟩

lemma recover (hf : relax g B ρ f < ∞) :
    ∃ a : ℕ → k.Plane → X, (∀ n, Admissible g ρ (a n)) ∧
    Tendsto (fun n => d₂ g p (a n) f) atTop (𝓝 0) ∧
    Tendsto (fun n => B.bill p (a n) univ) atTop (𝓝 (relax g B ρ f)) := by
  obtain ⟨δ,-,hd,hd'⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  obtain ⟨v,-,hv,hv'⟩ := exists_seq_strictAnti_tendsto' hf
  choose a ha d w using fun n => near_of_relax_lt (hv n).1 (hd n)
  have d := squeeze_zero (fun n => d₂_nonneg ..) (fun n => (d n).le) hd'
  exact ⟨a,ha,d,tendsto_of_le_liminf_of_limsup_le (relax_le ha d)
    ((limsup_le_limsup (.of_forall fun n => (w n).le)).trans_eq hv'.limsup_eq)⟩

variable [IsSurface S] [BorelSpace S]

private lemma lower_relax [Window.{u}] (hc : Coast g p) (f : ℕ → k.Plane → X) (h : k.Plane → X)
    (hf : ∀ n, Square g ρ (f n)) (hh : Square g ρ h)
    (hd : Tendsto (fun n => d₂ g p (f n) h) atTop (𝓝 0)) :
    relax g B ρ h ≤ liminf (fun n => relax g B ρ (f n)) atTop := by
  by_contra! hq
  obtain ⟨x,hlt,hx⟩ := exists_between hq
  have bad (δ : ℝ) (hδ : 0 < δ) : ∃ a, Admissible g ρ a ∧ d₂ g p a h < δ ∧ B.bill p a univ < x := by
    obtain ⟨n,hn,hd⟩ := ((frequently_lt_of_liminf_lt (h := hlt)).and_eventually
      (hd.eventually (gt_mem_nhds (half_pos hδ)))).exists
    obtain ⟨a,ha,d,w⟩ := near_of_relax_lt hn (half_pos hδ)
    exact ⟨a,ha,(d₂_triangle hc (adm_square hc.reg.cover.continuous ha) (hf n) hh).trans_lt
      ((add_lt_add d hd).trans_eq (add_halves δ)),w⟩
  obtain ⟨δ,-,hp,hl⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  choose a ha d w using fun n => bad (δ n) (hp n)
  have d := squeeze_zero (fun n => d₂_nonneg ..) (fun n => (d n).le) hl
  exact hx.not_ge ((relax_le ha d).trans
    (liminf_le_of_frequently_le (Eventually.of_forall fun n => (w n).le).frequently))

end

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} {f h : k.Plane → X}

lemma Ready.coast [Harbor] (hr : Ready g B ρ) : Coast g p := Harbor.coast hr.fleet hr.fits

variable [CompleteSpace X] [DiskSpace X] [PureSpace X]

lemma Ready.bill [Dry.{u}] (hr : Ready g B ρ) (hf : Admissible g ρ f) :
    ENNReal.ofReal (B.J p f) = B.bill p f univ := ENNReal.ofReal_toReal (Dry.finite hr hf).ne

private lemma convex_relax [Dry.{u}] [Harbor] [Fields.{u}] (hr : Ready g B ρ)
    (hf : Square g ρ f) (hh : Square g ρ h) (t : I) :
    relax g B ρ (fun x => chord (f x) (h x) t) ≤
      ENNReal.ofReal (1 - (t : ℝ)) * relax g B ρ f + ENNReal.ofReal (t : ℝ) * relax g B ρ h := by
  rcases eq_or_lt_of_le t.2.1 with ht|ht
  · simp [show t = 0 from Subtype.ext ht.symm]
  rcases eq_or_lt_of_le t.2.2 with ht'|ht'
  · simp [show t = 1 from Subtype.ext ht']
  have pt := sub_pos.mpr ht'
  rcases eq_or_lt_of_le (le_top (a := relax g B ρ f)) with hf'|hf'
  · simp [hf', ENNReal.mul_top (ENNReal.ofReal_pos.mpr pt).ne']
  rcases eq_or_lt_of_le (le_top (a := relax g B ρ h)) with hh'|hh'
  · simp [hh', ENNReal.mul_top (ENNReal.ofReal_pos.mpr ht).ne']
  obtain ⟨a,ha,da,wa⟩ := recover hf'
  obtain ⟨b,hb,db,wb⟩ := recover hh'
  obtain ⟨L⟩ := Fields.space ρ hr.coast
  have ta : Tendsto (fun n => L.pt (L.adm (ha n))) atTop (𝓝 (L.pt hf)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [L.dist_pt] using da)
  have tb : Tendsto (fun n => L.pt (L.adm (hb n))) atTop (𝓝 (L.pt hh)) :=
    tendsto_iff_dist_tendsto_zero.mpr (by simpa only [L.dist_pt] using db)
  have d := tendsto_iff_dist_tendsto_zero.mp (tendsto_chord ta tb (tendsto_const_nhds (x := t)))
  simp only [L.chord_pt,L.dist_pt] at d
  have hm n := L.chord_adm (ha n) (hb n) t
  refine ((relax_le hm d).trans (liminf_le_liminf ?_)).trans_eq
    ((ENNReal.Tendsto.const_mul wa (.inr ENNReal.ofReal_ne_top)).add
     (ENNReal.Tendsto.const_mul wb (.inr ENNReal.ofReal_ne_top))).liminf_eq
  refine .of_forall fun n => ?_
  rw [← hr.bill (hm n), ← hr.bill (ha n), ← hr.bill (hb n),
    ← ENNReal.ofReal_mul pt.le, ← ENNReal.ofReal_mul ht.le]
  exact (ENNReal.ofReal_le_ofReal (hr.convex (ha n) (hb n) t)).trans ENNReal.ofReal_add_le

private lemma eq_relax [Harbor] [Window.{u}] [LocalLSC.{u}] (hr : Ready g B ρ)
    (hf : Admissible g ρ f) :
    relax g B ρ f = B.bill p f univ := by
  have hc := hr.coast
  have s {x} (hx : Admissible g ρ x) := adm_square hc.reg.cover.continuous hx
  have L := LocalLSC.lower g hc.reg hc.hol hr.valid hr.preserves isOpen_univ
  have Lg {x} (hx : Admissible g ρ x) := L.global hx.eqv (hx.lip hc)
  refine le_antisymm (relax_le_self hf) (le_iInf fun a => le_iInf fun ha => le_iInf fun hd =>
    L.lower (fun n => (Lg (ha n)).1) (Lg hf).1 ?_ (fun n => (Lg (ha n)).2) (Lg hf).2)
  intro K _ _
  refine squeeze_zero (fun _ => integral_nonneg fun _ => sq_nonneg _) (fun n => ?_)
    (by simpa using hd.pow 2 :
      Tendsto (fun n => d₂ g p (a n) f ^ 2) atTop (𝓝 0))
  rw [d₂_sq]
  exact setIntegral_le_integral ((s (ha n)).gap_int hc (s hf)) (.of_forall fun _ => sq_nonneg _)

end

theorem Relaxation.of_prerequisites [Harbor] [Dry.{u}] [Fields.{u}] [Window.{u}] [LocalLSC.{u}] :
    Relaxation.{u} where
  facts hr := {
    lower := lower_relax hr.coast
    convex _ _ := convex_relax hr
    eq _ := eq_relax hr
    test _ := fun hf => ⟨adm_square hr.coast.reg.cover.continuous hf,
      (relax_le_self hf).trans_lt (Dry.finite hr hf)⟩
    congr := by
      intro f h hf hh hd
      exact le_antisymm
        ((lower_relax hr.coast (fun _ => h) _ (fun _ => hh) hf
          (by rw [d₂_comm, hd]; exact tendsto_const_nhds)).trans_eq tendsto_const_nhds.liminf_eq)
        ((lower_relax hr.coast (fun _ => f) _ (fun _ => hf) hh
          (by rw [hd]; exact tendsto_const_nhds)).trans_eq tendsto_const_nhds.liminf_eq)
  }

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
