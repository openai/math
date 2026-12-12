module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.Area
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SurfaceMeasures
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ZeroForm
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.PointwiseEnergy

/-!
# Bounds by polynomial-depth area measures

*Arithmetic estimates* §§C.10, E.9. Local Lipschitz bound on energy via MetricVelocity;
MeshCosts pasting; polynomial moments from CompatibleLocalPrices (via Lub).
Cf. FieldRecovery.Refrain for scalar estimates via Wash and Dye.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open Topology Filter Set MeasureTheory
open scoped ENNReal

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped NNReal
universe u

theorem Dye.LocalMeasureDensity.smul {T S : Type}
    [TopologicalSpace T] [ChartedSpace ℂ T] [MeasurableSpace S]
    {D : Dye T} {p : T → S} {μ : Measure S}
    (h : D.LocalMeasureDensity p μ) {k : ℝ≥0∞} (hk : k ≠ ∞) :
    LocalMeasureDensity (fun c z => k * D c z) p (k • μ) := by
  intro c s hs hs' hi
  rw [lintegral_const_mul' _ _ hk, Measure.smul_apply, h c hs hs' hi, smul_eq_mul]

variable {S T : Type}
    [TopologicalSpace S] [ChartedSpace ℂ S]
    [TopologicalSpace T] [ChartedSpace ℂ T]

variable [IsSurface S]

def Depth.silver (r : Depth S) (g : ConformalMetric S) (p : T → S) : Dye T :=
  fun c z => ENNReal.ofReal (g.speed (p ∘ c) z ^ 2) * ENNReal.ofReal (r.bound g (p (c z)) ^ 2)

variable {p : T → S}

theorem Depth.silver_tints [IsSurface T] [PreconnectedSpace S] [MeasurableSpace S] [BorelSpace S]
    (r : Depth S) (g : ConformalMetric S) (hp : Hol p) (he : IsLocalHomeomorph p) :
    (r.silver g p).LocalMeasureDensity p (r.wallet g) :=
  ((g.pullback_pull p hp he).tints_area hp he).withDensity he (ConformalMetric.dye_meas _)
    (((r.continuous_bound g).pow 2).measurable.ennreal_ofReal.aemeasurable)

variable {X : Type u} [MetricSpace X]

theorem Pitch.dirichlet {f : ℂ → X} {z : ℂ} {K : ℝ} (h : Pitch f z K) :
    dirichlet 1 f z ≤ K ^ 2 := by
  refine ge_of_tendsto
    (((continuous_id.pow 2).tendsto K).mono_left (nhdsWithin_le_nhds (s := Ioi K))) ?_
  filter_upwards [self_mem_nhdsWithin] with b hb
  let C : ℝ≥0 := ⟨b, (pitch_nonneg h).trans (le_of_lt hb)⟩
  obtain ⟨s,hs,hf⟩ := h.lip (show K < C from hb)
  exact dirichlet_one_lipschitz_bound hf hs

variable {r : Depth S} {g : ConformalMetric S} {f : T → X}

theorem Depth.Span.dirichlet_le (hr : r.Span g p f) (hp : Hol p)
    (he : IsLocalHomeomorph p) (c : Tile T) :
    pasteDye (dirichlet 1) f c ≤ᵐ[volume.restrict c.source] r.silver g p c := by
  filter_upwards [ae_restrict_mem c.open_source.measurableSet] with z hz
  have h := ((ConformalMetric.tension_pitch hp he c hz).mp (hr _)).dirichlet
  refine (ENNReal.ofReal_le_ofReal h).trans_eq ?_
  rw [mul_pow, ENNReal.ofReal_mul (sq_nonneg _), mul_comm]
  rfl

variable {B : Form X}

theorem cost_le (hB : MeshCosts.Bills B) (hf : Lip f) (c : Tile T) :
    pasteDye B.cost f c ≤ᵐ[volume.restrict c.source]
      fun z => 2 * pasteDye (dirichlet 1) f c z := by
  filter_upwards [hB.range c.open_source (hf c)] with z hz
  exact (ENNReal.ofReal_le_ofReal hz.2).trans_eq (by
    rw [ENNReal.ofReal_mul (by norm_num), ENNReal.ofReal_ofNat]; rfl)

theorem GridBounds.of_prerequisites [Lub] [MeshCosts.Wash.{u}] : GridBounds.{u} where
  solvent {S} _ _ _ _ _ {T} _ _ _ {g p X} _ _ _ {ρ f} hc hf := by
    have := hc.reg.connected
    have := hc.reg.base_connected
    have : Nonempty X := Nonempty.map f inferInstance
    have hl := hf.lip hc
    have he := hc.reg.cover.isLocalHomeomorph
    have pasted B h k := ((MeshCosts.Wash.bills (X := X) (B := B) h).hasPaste hc.reg hc.hol k hf.eqv hl).1
    have pdir := pasted _ (MeshCosts.blank_info X).1 (fun _ => (MeshCosts.blank_info X).2.1 _)
    rw [Form.bill, (MeshCosts.blank_info X).2.2.1] at pdir
    have d_le (r : Depth S) (hr : r.Span g p f) : paste (dirichlet 1) p f ≤ r.wallet g :=
      pdir.tints.mono (r.silver_tints g hc.hol he) he hc.reg.surj (hr.dirichlet_le hc.hol he)
    have b_le B h k :=
      (pasted B h k).tints.mono (pdir.tints.smul (k := 2) (by simp)) he hc.reg.surj
        (cost_le (MeshCosts.Wash.bills h) hl)
    obtain ⟨r,hr⟩ := hf.span
    have := (Lub.sound hc).wallet r
    have := isFiniteMeasure_of_le _ (d_le r hr)
    refine ⟨pdir, d_le, by infer_instance, pasted, b_le,
      fun B h k s hs => (b_le B h k).trans (by gcongr; exact d_le s hs),
      fun B h k => ?_⟩
    rw [← Nat.cast_ofNat (R := ℝ≥0∞) (n := 2), Nat.cast_smul_eq_nsmul] at b_le
    exact isFiniteMeasure_of_le _ (b_le B h k)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
