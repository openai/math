module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatEquivariantPatching
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatRelaxation
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatEulerComparison

/-!
# Proximal steps yield local records
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  [IsSurface S] [BorelSpace S]
  {k : Kind} {p : k.Plane → S} {g : ConformalMetric S}
  {U K : Set ℂ}
  [Harbor]
  (i : Page p)
  (hm : Mat U K) (hs : U ⊆ i.t.source)

section
variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
  [LocalLSC.{u}] [Dry.{u}] (hb : LocalCostLaws B)
include hm hs hr hb

lemma Ready.entry {f} (hf : Admissible g ρ f) (x : ℂ → X) (he : EqOn (f ∘ i.c) x U) :
    B.J p f = pay B K x + (B.bill p f).real (i.t '' K)ᶜ := by
  have hc := hr.coast
  have m := (hm.cp.image_of_continuousOn (i.t.continuousOn.mono (hm.sub.trans hs))).measurableSet
  have hh := LocalLSC.lower g hc.reg hc.hol hr.valid hr.preserves isOpen_univ
  have co := (hh.global hf.eqv (hf.lip hc)).2.page i (hm.sub.trans hs)
    hm.cp.measurableSet (mapsTo_univ _ _)
  have hloc := (hf.lip hc i.c).mono (hs.trans i.sub)
  have pay : (B.bill p f).real (i.t '' K) = pay B K (f ∘ i.c) := by
    rw [Measure.real, co, ←integratedCost_ofReal hb hm hloc, pay,
      ENNReal.toReal_ofReal (integral_nonneg_of_ae (hb.sign hm hloc))]
  have hp := pay.trans (integral_congr_ae (ae_restrict_of_ae_restrict_of_subset hm.sub
    (hb.eq hm.op hloc he)))
  have : IsFiniteMeasure (B.bill p f) := ⟨Dry.finite hr hf⟩
  rw [Heat.pay, ← hp]
  exact (measureReal_add_measureReal_compl m).symm

lemma Ready.sheet_diff {f h} (hf : Admissible g ρ f) (hh : Admissible g ρ h)
    (he : EqOn h f (p ⁻¹' (i.t '' K)ᶜ)) {y} (hy : EqOn (h ∘ i.c) y U) :
    B.J p h - B.J p f = FieldRecovery.diff B K (f ∘ i.c) y := by
  have hc := hr.coast
  have k := LocalLSC.lower g hc.reg hc.hol hr.valid hr.preserves
    (hm.cp.image_of_continuousOn (i.t.continuousOn.mono
      (hm.sub.trans hs))).isClosed.isOpen_compl
  obtain ⟨lh,ch⟩ := k.global hh.eqv (hh.lip hc)
  obtain ⟨lf,cf⟩ := k.global hf.eqv (hf.lip hc)
  have ce := congrArg (fun μ : Measure S => μ.real univ) (k.unique lh lf he ch cf)
  simp only [Measure.real, Measure.restrict_apply_univ] at ce
  rw [hr.entry i hm hs hb hh _ hy, hr.entry i hm hs hb hf _ (eqOn_refl ..),
    Measure.real, ce]
  exact add_sub_add_right_eq_sub _ _ _
end

section
variable [Window.{u}]
  {X : Type u} [MetricSpace X] {ρ : deck p →* (X ≃ᵢ X)} (hc : Coast g p)
  {w : ℂ → ℝ} (hw : EqOn w (fun z => g.stretch i.t z ^ 2) U)
include hm hs hc hw
omit [Harbor]

lemma Square.entry {a f} (ha : Square g ρ a) (hf : Square g ρ f)
    (x : ℂ → X) (he : EqOn (f ∘ i.c) x U) :
    d₂ g p f a ^ 2 =
      reading K (Heat.apart (a ∘ i.c) x) w +
      ∫ z in (i.t '' K)ᶜ, gap p a f z ^ 2 ∂g.area := by
  have m := (hm.cp.image_of_continuousOn (i.t.continuousOn.mono (hm.sub.trans hs))).measurableSet
  have int := ha.gap_int hc hf
  rw [d₂_comm, d₂_sq, ← integral_add_compl m int,
    (weigh i.t g hm.cp.measurableSet (hm.sub.trans hs) int.integrableOn).2]
  congr 1
  apply setIntegral_congr_fun hm.cp.measurableSet
  intro z hz
  beta_reduce
  rw [mul_comm, i.value, gap_apply hc.reg ha.eqv hf.eqv, hw (hm.sub hz)]
  unfold Heat.apart
  rw [← he (hm.sub hz)]
  rfl

lemma Square.sheet_diff {a f h} (ha : Square g ρ a) (hf : Square g ρ f) (hh : Square g ρ h)
    (he : EqOn h f (p ⁻¹' (i.t '' K)ᶜ)) {y} (hy : EqOn (h ∘ i.c) y U) :
    d₂ g p h a ^ 2 - d₂ g p f a ^ 2 =
      reading K (Heat.apart (a ∘ i.c) y) w -
      reading K (Heat.apart (a ∘ i.c) (f ∘ i.c)) w := by
  have m := (hm.cp.image_of_continuousOn (i.t.continuousOn.mono
    (hm.sub.trans hs))).measurableSet.compl
  have eq : EqOn (fun z => gap p a h z ^ 2) (fun z => gap p a f z ^ 2) (i.t '' K)ᶜ := by
    rintro z hz
    obtain ⟨z,rfl⟩ := hc.reg.surj z
    beta_reduce
    rw [gap_apply hc.reg ha.eqv hh.eqv, gap_apply hc.reg ha.eqv hf.eqv, he hz]
  rw [ha.entry i hm hs hc hw hh _ hy, ha.entry i hm hs hc hw hf _ (eqOn_refl ..),
    setIntegral_congr_fun m eq]
  exact add_sub_add_right_eq_sub _ _ _
end

variable
  {X : Type u} [MetricSpace X] [WSpace X] [Space X]
  [CompleteSpace X] [DiskSpace X] [PureSpace X]
  {B : Form X} {ρ : deck p →* (X ≃ᵢ X)} (hr : Ready g B ρ)
  [Dry.{u}]
include hr

lemma Prox.bound {a f} {τ : ℝ} (ht : 0 < τ)
    (hp : Prox g B ρ a τ f) (hf : Test g B ρ f)
    {h} (hh : Admissible g ρ h) :
    2 * τ * price g B ρ f + d₂ g p f a ^ 2 ≤ 2 * τ * B.J p h + d₂ g p h a ^ 2 := by
  have sc : 0 < 2 * τ := by positivity
  have h := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨(Dry.finite hr hh).ne, ENNReal.ofReal_ne_top⟩)
    ((hp.min h (adm_square hr.coast.reg.cover.continuous hh)).trans
      (add_le_add_left (relax_le_self hh) _))
  rw [objective, ENNReal.toReal_add hf.finite.ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_add (Dry.finite hr hh).ne ENNReal.ofReal_ne_top,
    ENNReal.toReal_ofReal (by positivity), ENNReal.toReal_ofReal (by positivity)] at h
  have h := mul_le_mul_of_nonneg_left h sc.le
  rwa [mul_add, mul_div_cancel₀ _ sc.ne', mul_add, mul_div_cancel₀ _ sc.ne'] at h

variable
  [LocalLSC.{u}] [Hull] [Window.{u}]
include hm hs

lemma Prox.coats (hb : LocalCostLaws B)
    {w : ℂ → ℝ} (hw : EqOn w (fun z => g.stretch i.t z ^ 2) U)
    {a f} {τ : ℝ} (ht : 0 < τ)
    (hp : Prox g B ρ a τ f) (ha : Square g ρ a) (hf : Test g B ρ f) :
    LocalEulerLimit U K w τ (a ∘ i.c) (f ∘ i.c) := by
  have hc := hr.coast
  obtain ⟨F,had,hd,hj⟩ := recover hf.finite
  have sq n := adm_square hc.reg.cover.continuous (had n)
  refine ⟨ha.fog i hc hm.cp (hm.sub.trans hs), B, fun n => F n ∘ i.c,
    fun n => 2 * τ * B.J p (F n) + d₂ g p (F n) a ^ 2 -
      (2 * τ * price g B ρ f + d₂ g p f a ^ 2), hr.valid,
    hp.square.lifted i hc (.of_forall sq) hd hm.cp (hm.sub.trans hs), ?_, fun n => ?_⟩
  · have hd : Tendsto (fun n => d₂ g p (F n) a) atTop (𝓝 (d₂ g p f a)) := by
      apply tendsto_iff_dist_tendsto_zero.mpr
      refine squeeze_zero (fun _ => dist_nonneg) (fun n => ?_) hd
      rw [Real.dist_eq]
      have h := d₂_triangle hc hp.square (sq n) ha
      rw [d₂_comm _ _ f (F n)] at h
      exact abs_sub_le_iff.mpr ⟨by linarith only [d₂_triangle hc (sq n) hp.square ha],
        by linarith only [h]⟩
    have hj : Tendsto (fun n => B.J p (F n)) atTop (𝓝 (price g B ρ f)) :=
      (ENNReal.tendsto_toReal hf.finite.ne).comp hj
    exact sub_self (2 * τ * price g B ρ f + d₂ g p f a ^ 2) ▸ ((hj.const_mul (2*τ)).add (hd.pow 2)).sub_const _
  · refine ⟨((had n).lip hc i.c).mono (hs.trans i.sub), fun y hy he => ?_⟩
    obtain ⟨h,hh,he,hey⟩ := i.sew hc.reg hm hs (had n) hy he
    rw [← hr.sheet_diff i hm hs hb (had n) hh he hey]
    linarith only [ha.sheet_diff i hm hs hc hw (sq n)
      (adm_square hc.reg.cover.continuous hh) he hey, hp.bound hr ht hf hh]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
