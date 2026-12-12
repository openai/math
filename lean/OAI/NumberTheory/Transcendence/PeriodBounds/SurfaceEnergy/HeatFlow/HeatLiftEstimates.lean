module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatExponentialMass
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRelaxation

/-!
# Lift estimates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}

structure Buoy (g : ConformalMetric S) (p : k.Plane → S) : Prop where
  coast : Coast g p
  model : Model k p
  fits : Fits k p g

namespace Buoy

variable (hp : Buoy g p) (m : Face k)
  {X : Type u} [MetricSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}
include hp

section
omit [MeasurableSpace S] [IsSurface S] [BorelSpace S]
lemma cont : Continuous p := hp.coast.reg.cover.continuous
lemma loc : IsLocalHomeomorph p := hp.coast.reg.cover.isLocalHomeomorph
end

open OAI.NumberTheory.Transcendence.Exponential.Flow.CountLift

lemma fibers [Keel] {P : k.Plane → Prop} (h : ∀ᵐ x ∂m.g.area, P x) :
    ∀ᵐ y ∂g.area, ∀ x, p x = y → P x := by
  rw [(Keel.pull hp.fits m.fits).area_eq hp.model.hol hp.loc] at h
  have f := measurable_fiber (countLift_split hp.loc)
  apply (Measure.ae_ae_of_ae_bind f.aemeasurable h).mono
  intro y hy x hx
  change ∀ᵐ x ∂(Measure.count.restrict (p ⁻¹' {y})), P x at hy
  rw [ae_restrict_iff' (hp.cont.measurable (measurableSet_singleton _)), Measure.ae_count_iff] at hy
  exact hy x hx

lemma dense {P : S → Prop} (h : ∀ᵐ x ∂g.area, P x) : Dense {x | P (p x)} :=
  (Measure.dense_of_ae h).preimage hp.loc.isOpenMap

lemma equivariant [Keel] {f u : k.Plane → X} (he : Equivariant ρ f)
    (hu : Continuous u) (h : u =ᵐ[m.g.area] f) :
    Equivariant ρ u ∧ ∀ᵐ y ∂g.area, ∀ x, p x = y → u x = f x := by
  have e := hp.fibers m h
  refine ⟨fun γ x => ?_,e⟩
  refine closure_minimal ?_ (isClosed_eq (hu.comp γ.val.continuous)
    ((ρ γ).continuous.comp hu)) (hp.dense e x)
  intro z hz
  change u (γ.val z) = _
  simp only [Function.comp_apply]
  rw [hz (γ.val z) (γ.property z),hz z rfl,he]

variable [Window.{u}]

lemma unique {f u : k.Plane → X} (hf : Square g ρ f) (hu : Square g ρ u)
    (cf : Continuous f) (cu : Continuous u) (e : d₂ g p f u = 0) : f = u :=
  funext fun x => closure_minimal (fun x hx => by exact hx x rfl) (isClosed_eq cf cu)
    (hp.dense ((d₂_eq_zero hp.coast hf hu).mp e) x)

variable [QuotientMetricLaws]

lemma cost (q) :
    ∃ a ≥ 0, ∃ B ≥ 0, ∀ R, 0 ≤ R → ∀ K, K ⊆ closedBall q R →
      ∀ {f h : k.Plane → X}, Square g ρ f → Square g ρ h →
        IntegrableOn (fun x => dist (f x) (h x)^2) K m.g.area ∧
        (∫ x in K, dist (f x) (h x)^2 ∂m.g.area) ≤
          B * Real.exp (a*R) * d₂ g p f h ^ 2 := by
  obtain ⟨a,b,l⟩ := QuotientMetricLaws.map_le hp.model hp.fits m.fits q
  refine ⟨|a|,abs_nonneg _,Real.exp b,(Real.exp_pos _).le,fun R hR K hK f h hf hh => ?_⟩
  have pm := hp.cont.measurable
  let L := Real.exp (a*R+b)
  have low : ((m.g.area.restrict K).map p) ≤ ENNReal.ofReal L • g.area :=
    (Measure.map_mono (Measure.restrict_mono hK le_rfl) pm).trans (l R hR)
  have i := (hf.gap_int hp.coast hh).smul_measure (c := ENNReal.ofReal L)
    ENNReal.ofReal_ne_top
  have j := i.mono_measure low
  simp_rw [←gap_apply hp.coast.reg hf.eqv hh.eqv]
  refine ⟨j.comp_measurable pm, ?_⟩
  rw [←integral_map pm.aemeasurable j.aestronglyMeasurable]
  apply (integral_mono_measure low (.of_forall fun _ => sq_nonneg _) i).trans
  rw [integral_smul_measure, ENNReal.toReal_ofReal (show 0 ≤ L from (Real.exp_pos _).le),
    smul_eq_mul,←d₂_sq,←Real.exp_add]
  exact mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (by
    linarith [mul_le_mul_of_nonneg_right (le_abs_self a) hR])) (sq_nonneg _)

lemma readable {B : Form X} {f} (hf : Test g B ρ f) : Readable m f := by
  have : Nonempty k.Plane := by cases k <;> unfold Kind.Plane <;> infer_instance
  let q : k.Plane := Classical.ofNonempty
  obtain ⟨a,_,C,_,l⟩ := hp.cost m (ρ := ρ) q
  obtain ⟨u,hu,t,-⟩ := recover hf.finite
  simp_rw [fun n => d₂_comm g p (u n) f] at t
  intro K hk ε he
  obtain ⟨R,hR,k⟩ := hk.isBounded.subset_closedBall_lt 0 q
  obtain ⟨n,hn⟩ := (((t.pow 2).const_mul (C * Real.exp (a*R))).eventually
    (eventually_le_nhds (b := ε) (by simpa using he))).exists
  have z := l R hR.le K k hf.toSquare (adm_square hp.cont (hu n))
  exact ⟨u n,(hu n).continuous hp.cont,z.1,z.2.trans hn⟩

lemma tally {F : ℝ → k.Plane → X} {f : k.Plane → X} (hf : Square g ρ f) (h : ∀ t ≥ 0, Square g ρ (F t))
    (b : ∀ T : ℝ, ∃ B ≥ 0, ∀ t ∈ Icc 0 T, d₂ g p (F t) f ^ 2 ≤ B) :
    Tally m (fun t x => dist (F t x) (f x)^2) := by
  constructor
  · intro x t ht
    obtain ⟨_,_,_,_,l⟩ := hp.cost m (ρ := ρ) x
    exact (l _ zero_le_one _ .rfl (h t ht) hf).1
  · intro q T
    obtain ⟨a,ha,C,hC,l⟩ := hp.cost m (ρ := ρ) q
    obtain ⟨B,hB,z⟩ := b T
    refine ⟨a,ha,C * Real.exp a * Real.exp a * B, by positivity, fun t ht x => ?_⟩
    have sub : closedBall x 1 ⊆ closedBall q (dist q x + 1) := by
      exact closedBall_subset_closedBall' (by rw [dist_comm x q]; linarith)
    apply (l _ (by positivity) _ sub (h t ht.1) hf).2.trans
    rw [mul_add,mul_one,Real.exp_add]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (radialWeight_lower q ha x) (Real.exp_pos _).le) hC)
      (z t ht) (sq_nonneg _) (by have := halo_pos q a x; positivity)).trans_eq (by ring)

variable [Keel]
omit [MeasurableSpace S] [BorelSpace S] [QuotientMetricLaws] [Window.{u}]

lemma vine (d : Depth S) : GrowthWeight d.m (d.bound g ∘ p) := by
  have := hp.coast.reg.base_connected
  refine ⟨fun _ => d.bound_pos _ _,d.m_nonneg,(d.continuous_bound _).comp hp.cont,
    fun x y => (d.slide g (p x) _).trans ?_⟩
  exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow
    (add_nonneg zero_le_one (g.d_nonneg ..))
    (add_le_add le_rfl ((Keel.mile hp.model hp.fits).d_le x y)) d.m_nonneg)
      (d.bound_pos _ _).le

lemma pitch {f : k.Plane → X} {x L} :
    Pitch f x L ↔ g.BondDomination p f x L :=
  ConformalMetric.pitch_tension (((Keel.mile hp.model hp.fits).local_eq x).mono fun _ => Eq.symm)

lemma veil {f : k.Plane → X} {d : Depth S} (hd : d.Span g p f) :
    SupportedAction (d.bound g ∘ p) 1 f := fun x => hp.pitch.mpr (by rw [one_mul]; exact hd x)

lemma adm {d : Depth S} {c} (hc : 0 < c)
    {f} (he : Equivariant ρ f) (h : SupportedAction (d.bound g ∘ p) c f) :
    Admissible g ρ f := by
  refine ⟨he,⟨d.base,c*d.C,mul_pos hc d.pos,d.m,d.m_nonneg⟩, fun x => ?_⟩
  simpa [Depth.bound,mul_assoc] using hp.pitch.mp (h x)

end Buoy
end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
