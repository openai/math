module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.FieldTails
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CutoffTransfer
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.QuotientMetric
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.KernelCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatDepthIntegrability
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.ScalarPrimitive
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.LipschitzFields
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Composition
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspHardy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.EnergyComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy
import OAI.NumberTheory.Transcendence.Arcs.Chart

/-!
# Tail estimate for fields

*Arithmetic estimates* §F.14. Cusp control of the gap between two maps f and h using
a third b with given distance bounds.

Using the paired inequality at the midpoint bounds total energy of the
b, h gap by twice the sum of costs of b and h. As in Expo ClosedRealization etc.,
use a common finite Roof, where approximants satisfy the closed-surface
estimates, and continuity transfers the inequality. Need actual
Lip approximants here rather than Hold as in ClosedRealization. See also
FieldRecovery.Couple for another midpoint application.

Finally apply the `BrineTail` scalar inequality.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates

open SurfaceEnergy FieldRecovery OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter MeasureTheory
open scoped ENNReal

universe u

section
variable {S : Type}
  [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
  [MeasurableSpace S] [BorelSpace S]

-- constant Paste as in area_tail
lemma power_zero : FieldRecovery.power (fun _ : S => 0) = 0 :=
  have h : HasPaste (dirichlet 1) id (fun _ : S => (0 : ℝ)) 0 :=
    fun _ _ _ _ _ => by simp [Function.comp_def, dirichlet_const]
  h.paste.tints.unique h.tints (Homeomorph.refl S).isLocalHomeomorph Function.surjective_id

section
variable {X : Type u} [MetricSpace X]
  [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X] [PureSpace X]
  [PairedData.{u}] [ScalarPrimitive]

omit [MeasurableSpace S] [BorelSpace S] in
lemma midpoint [CompactSpace S] [Nonempty X]
    {f g : S → X} (hf : Lip f) (hg : Lip g) :
    due (FieldRecovery.gap f g) ≤ 2 * (due f + due g) := by
  borelize S
  let t := fun _ : S => halfTime
  have z : signed f g t = fun _ => 0 := by ext; simp [signed, t]
  have k := PairedData.closed.pair hf hg (t := t) (.frozen _)
  rw [z, power_zero, measureReal_zero_apply] at k
  have h : 0 ≤ due (meet f g t) + due (meet g f t) :=
    add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  rw [due_real (gap_lip hf hg)]
  linarith
end

variable {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
  {p : T → S} {g : ConformalMetric S} {X : Type u} [MetricSpace X]
  {ρ : deck p →* (X ≃ᵢ X)}
  {b f h : T → X}

omit [MeasurableSpace S] [BorelSpace S] [IsSurface T] in
lemma gap_good (hc : Coast g p) (hb : Admissible g ρ b) (hh : Admissible g ρ h) :
    Lip (Heat.gap p b h) ∧
    FieldRecovery.gap b h = Heat.gap p b h ∘ p ∧
    Admissible g (p := p) 1 (FieldRecovery.gap b h) := by
  obtain ⟨r,hr⟩ := Heat.gap_span hc.reg hb hh
  have e : FieldRecovery.gap b h = Heat.gap p b h ∘ p :=
    (funext (Heat.gap_apply hc.reg hb.eqv hh.eqv)).symm
  rw [e]
  refine ⟨(lip_iff_lipAt g).mpr (fun x => ⟨_,ConformalMetric.tension_id.mp (hr x)⟩),
    rfl, ?_, r, (Depth.span_pre hc.reg).mpr hr⟩
  exact fun γ x => congrArg (Heat.gap p b h) (γ.property x)

lemma blank_preserved (g : ℝ → ℝ) : blank.MapsTo blank g :=
  fun _ _ _ _ => Eventually.of_forall fun _ => rfl

section
variable [Space X] [WSpace X] [CompleteSpace X] [DiskSpace X] [PureSpace X]

lemma limit_midpoint [Lub] [Hoist] [Nets.{u}] [Nets.{0}] [PairedData.{u}] [ScalarPrimitive]
    (hc : Coast g p) {B : Form X} (hB : B.Valid)
    (hi : ∀ γ, B.MapsTo B (ρ γ)) (hr : (range ρ).Finite)
    (hb : Admissible g ρ b) (hh : Admissible g ρ h) :
    blank.J p (FieldRecovery.gap b h) ≤ 2 * (B.J p b + B.J p h) := by
  have := hc.reg.connected
  have : Nonempty X := Nonempty.map b inferInstance
  have : Finite ρ.range := hr
  obtain ⟨r,hk⟩ := Hoist.small_roof hc.reg hc.hol (Lub.sound hc).cap _ (Subgroup.finiteIndex_ker ρ)
  obtain ⟨F,hF⟩ := (Nets.find hc hb r hk).simple
  obtain ⟨G,hG⟩ := (Nets.find hc hh r hk).simple
  have d : 0 < (Nat.card (deck r.b) : ℝ) := by exact_mod_cast Nat.card_pos
  apply le_of_mul_le_mul_left _ d
  rw [mul_left_comm _ 2, mul_add _ (B.J ..)]
  exact le_of_tendsto_of_tendsto'
    (Nets.land hc ScalarPrimitive.valid (fun _ => blank_preserved _) (gap_good hc hb hh).2.2
      ((hF.pair hG).post LipschitzWith.dist)).real
    (((Nets.land hc hB hi hb hF).real.add (Nets.land hc hB hi hh hG).real).const_mul 2)
    (fun n => midpoint (hF.lip n) (hG.lip n))
end

lemma measure_gap [GridBounds.{0}] [MeshCosts.Wash.{0}]
    (hc : Coast g p) (hb : Admissible g ρ b) (hh : Admissible g ρ h) :
    ∃ μ : Measure S, μ.real univ = blank.J p (FieldRecovery.gap b h) ∧ IsFiniteMeasure μ ∧
      HasPaste (dirichlet 1) id (Heat.gap p b h) μ := by
  obtain ⟨hl,e,adm⟩ := gap_good hc hb hh
  have sol := GridBounds.solvent hc adm
  have := sol.bill _ blank_local (fun _ => blank_preserved _)
  have ha := ((MeshCosts.Wash.bills blank_local).hasPasteId hl).1
  have hu := (CoverCosts.Glass.descend hc.reg.cover.isLocalHomeomorph hc.reg.surj
    (p := p) (b := id) (Homeomorph.refl S).isLocalHomeomorph rfl Nat.zero_lt_one (by simp)
    (sol.hasBill _ blank_local (fun _ => blank_preserved _)) hc.hol _ e ha).1
  rw [Nat.cast_one, div_one] at hu
  rw [blank_cost] at ha
  refine ⟨_,?_,⟨?_⟩,ha⟩
  · rw [Form.J, Measure.real, hu]
  · rw [← hu]
    exact measure_lt_top _ _

lemma test [GridBounds.{0}] [MeshCosts.Wash.{0}] [Heat.Harbor] (hc : Coast g p)
    (hb : Admissible g ρ b) (hf : Admissible g ρ f) (hh : Admissible g ρ h)
    (M : ℝ) (hM : ∀ x, dist (b x) (f x) ≤ M) :
    ∃ μ : Measure S, μ.real univ = blank.J p (FieldRecovery.gap b h) ∧
      Test g (fun x => Heat.gap p b h x + M) (fun x => Heat.gap p f h x ^ 2) μ := by
  obtain ⟨μ,e,hm,ha⟩ := measure_gap hc hb hh
  have hl := (gap_good hc hb hh).1.thenLocal
    (isometry_add_right M).lipschitzWith.locallyLipschitz
  refine ⟨μ,e,hl,hm,?_,?_,(gap_good hc hf hh).1.continuous.pow 2,?_,?_⟩
  · intro c s hs ms hi
    rw [ha c s hs ms hi]
    refine lintegral_congr fun z => congrArg _ (dirichlet_congr_dist ?_)
    exact Eventually.of_forall fun _ => ((isometry_add_right M).dist_eq ..).symm
  · intro c
    rw [← blank_cost]
    exact (MeshCosts.Wash.bills blank_local).measurable c.open_source (hl c)
  · obtain ⟨r,hr⟩ := Heat.gap_span hc.reg hf hh
    exact Heat.Harbor.scalar hc r hr
  · intro y
    obtain ⟨x,rfl⟩ := hc.reg.surj y
    rw [Heat.gap_apply hc.reg hb.eqv hh.eqv, Heat.gap_apply hc.reg hf.eqv hh.eqv]
    refine ⟨sq_nonneg _, pow_le_pow_left₀ dist_nonneg ?_ _⟩
    linarith [hM x, dist_triangle_left (f x) (h x) (b x)]

end

public theorem of_prerequisites [Lub] [Hoist] [Nets.{u}] [Nets.{0}]
    [PairedData.{u}] [ScalarPrimitive] [GridBounds.{0}] [MeshCosts.Wash.{0}] [Heat.Harbor]
    [Hull] [Keel] :
    TailMetricEstimates.{u} := by
  constructor
  intro S _ _ _ _ _ k p g hp hg ε he
  have hc := Heat.Harbor.coast hp hg
  have := Heat.Harbor.finite hc
  obtain ⟨K,hk,C,hc0,hk'⟩ := scalar hp hg (ε / 8) (by positivity)
  have ho : IsOpenQuotientMap p :=
    ⟨hc.reg.surj, hp.cover.continuous, hp.cover.isOpenMap⟩
  have := Keel.proper k
  obtain ⟨L,hl,rfl⟩ := Arcs.Scene.compact_lift_of_quotient ho hk
  refine ⟨L,hl,(g.area.real univ + ε / 4) + 2 * C,by positivity,?_⟩
  intro X _ _ _ _ _ _ B ρ hB _ hi hr b f h hb hf hh M N hM _ mb nh
  obtain ⟨μ,e,ht⟩ := test hc hb hf hh M mb
  have v : ∀ y ∈ p '' L, Heat.gap p f h y ^ 2 ≤ N ^ 2 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Heat.gap_apply hc.reg hf.eqv hh.eqv]
    exact pow_le_pow_left₀ dist_nonneg (nh x hx) _
  have l : ∀ y ∈ p '' L, (Heat.gap p b h y + M) ^ 2 ≤ 8 * M ^ 2 + 2 * N ^ 2 := by
    rintro _ ⟨x,hx,rfl⟩
    rw [Heat.gap_apply hc.reg hb.eqv hh.eqv]
    apply le_trans (b := (2*M + N) ^ 2)
    · apply pow_le_pow_left₀ (by positivity)
      linarith only [mb x, nh x hx, dist_triangle (b x) (f x) (h x)]
    · linarith only [sq_nonneg (2*M - N)]
  rw [Heat.d₂_sq]
  refine (hk' ht (by positivity) (by positivity) v l).trans ?_
  rw [e]
  have hj := limit_midpoint.{u} hc hB hi hr hb hh
  have j0 : 0 ≤ B.J p b + B.J p h := add_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  linarith only [mul_le_mul_of_nonneg_left hj hc0, mul_nonneg hc0 (sq_nonneg N),
    mul_nonneg (show 0 ≤ g.area.real univ + ε / 4 by positivity) j0]

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.TailMetricEstimates
