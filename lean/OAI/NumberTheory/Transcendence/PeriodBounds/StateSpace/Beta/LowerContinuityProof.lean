module

import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.CompositionBounds
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BondDomination
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.BallEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.LowerContinuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FixedTarget
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatLocalLowerBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.SurfaceCosts

/-!
# Lower semicontinuity for field costs

Proof of the `Sun` specification. Smooth case from `Heat.LocalLSC`:
can apply with mere pointwise convergence given the regularity budget.
PL case as in `MeshCosts.Still`.

Credits: in addition to general acknowledgments, see `Heat.WindowProof`
(especially `gap_span`, `uniform_l2`: similar code here for obtaining
a common span and using dominated convergence), `SurfaceMetric.Tight` for the
majorant, `Heat.Relax` (global application of LocalLSC).
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Expo

open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology
open scoped OAI.Analysis.Harmonic OAI.NumberTheory.Transcendence.Schanuel ENNReal NNReal

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
open MeasureTheory Set MetricMesh

universe u

variable {X : Type u} [MetricSpace X] [CompleteSpace X] [Nonempty X]
  [WSpace X] [Space X] [DiskSpace X] [PureSpace X]
variable {ρ : deck p →* (X ≃ᵢ X)} {B : Form X}

lemma stage_light [MeshCosts.Still.{0,u}] [MeshCosts.CuspComparison.{u}]
    [T2Space S] (hp : Reg p)
    {ι : Type} [Finite ι] (M : Mesh ι) (g : Cloth ι) (q : ι → ℂ → S) (ℓ : ι → ℂ → T)
    (hM : M.Closed) (hg : g.Smooth)
    (hq : M.Presents q) (hℓ : Lifts q p ℓ)
    (b : ℝ≥0) (hB : B.Valid) :
    UniformLowerEstimate (.stage hp M g q ℓ hM hg hq hℓ) b ρ B where
  bound :=
    (MeshCosts.meshJ_bound.{u} hg b).imp (fun _ h _ _ hf => h hB.toLocal hf M)
  lower _ sf _ _ hl _ hr :=
    MeshCosts.Still.lsc hB M hg (.of_forall sf) (fun i z _ => hl (ℓ i z)) hr

lemma loops {Y : Type*} [MetricSpace Y] {Ω : Expo p} {b : Ω.Budget}
    {ρ : deck p →* (Y ≃ᵢ Y)} {B : Form Y} (d : UniformLowerEstimate Ω b ρ B)
    {f : Circle → T → Y} (ef : ∀ z, Equivariant ρ (f z))
    (sf : ∀ z, Ω.Span b (f z)) (cf : ∀ x, Continuous (fun z => f z x)) :
    Measurable (fun z => Ω.J B (f z)) ∧ Integrable (fun z => Ω.J B (f z)) OAI.Analysis.Harmonic.circleMeasure := by
  have hl : LowerSemicontinuous (fun z => Ω.J B (f z)) := by
    intro z r hr
    change ∀ᶠ x in 𝓝 z, (Ω.J B ∘ f) x ∈ Ioi r
    rw [← tendsto_principal, tendsto_iff_seq_tendsto]
    intro u hu
    rw [tendsto_principal]
    exact d.lower (fun n => ef (u n)) (fun n => sf (u n)) (ef z) (sf z)
      (fun x => ((cf x).tendsto z).comp hu) r hr
  obtain ⟨K, h⟩ := d.bound
  refine ⟨hl.measurable, Integrable.of_bound hl.measurable.aestronglyMeasurable K
    (.of_forall fun z => ?_)⟩
  have h := h (ef z) (sf z)
  rw [Real.norm_of_nonneg h.1]
  exact h.2

section GeometricPeriods

variable [ChartedSpace ℂ S] [IsSurface S] [MeasurableSpace S] [BorelSpace S]
variable [ChartedSpace ℂ T] [IsSurface T] {g : ConformalMetric S} [Lub] [GridBounds.{u}]

omit [Nonempty X] [DiskSpace X] [PureSpace X] in
lemma shore_bound (hc : Coast g p) (b : Depth S)
    (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) :
    ∃ K : ℝ, ∀ ⦃f⦄, Equivariant ρ f → b.Span g p f → B.J p f ∈ Set.Icc 0 K := by
  have := (Lub.sound hc).wallet b
  refine ⟨(2 * b.wallet g univ).toReal, fun f e h => ⟨ENNReal.toReal_nonneg, ?_⟩⟩
  have sol := GridBounds.solvent hc (f := f) (ρ := ρ) ⟨e, _, h⟩
  exact ENNReal.toReal_mono
    (ENNReal.mul_ne_top (by simp) (measure_ne_top _ _)) (sol.bill_le B hB.toLocal hm b h univ)

omit [ChartedSpace ℂ T] [IsSurface T] [Lub] [GridBounds.{u}] in
lemma compact_DCT [ConnectedSpace S] [IsFiniteMeasure g.area] (r : Depth S)
    {a : ℕ → S → ℝ} (ha : ∀ n, r.Span g id (a n))
    (hl : ∀ x, Tendsto (fun n => a n x) atTop (𝓝 0))
    {K : Set S} (hc : IsCompact K)
    (hint : ∀ n, IntegrableOn (fun x => a n x ^ 2) K g.area) :
    Tendsto (fun n => ∫ x in K, a n x ^ 2 ∂g.area) atTop (𝓝 0) := by
  let b := r.base
  let m (x : S) := r.bound g b * (1 + g.d b x) ^ r.m * g.d b x
  have cd : Continuous (g.d b) :=
    g.continuous_d.comp (f := fun x => (b, x)) (continuous_const.prodMk continuous_id)
  have cm : Continuous m := (continuous_const.mul
    ((continuous_const.add cd).rpow_const fun _ => Or.inr r.m_nonneg)).mul cd
  rw [← show (∫ _ in K, (0:ℝ) ∂g.area) = 0 by simp]
  refine tendsto_integral_filter_of_dominated_convergence (fun x => (m x + 1)^2)
    (.of_forall fun n => (hint n).aestronglyMeasurable) ?_
    (((cm.add continuous_const).pow 2).continuousOn.integrableOn_compact hc)
    (.of_forall fun x => by simpa using (hl x).pow 2)
  filter_upwards [Metric.tendsto_nhds.mp (hl b) 1 zero_lt_one] with n hn
  refine .of_forall fun x => ?_
  rw [Real.norm_of_nonneg (sq_nonneg _), ← sq_abs (a n x)]
  apply pow_le_pow_left₀ (abs_nonneg _)
  rw [← Real.norm_eq_abs, ← dist_zero_right]
  apply (dist_triangle _ (a n b) _).trans
  rw [dist_comm (a n x)]
  exact add_le_add ((ha n).dist_le _ _) hn.le

open Heat

omit [Nonempty X] in
lemma shore_light [LocalLSC.{u}]
    (hc : Coast g p) (b : Depth S)
    (hB : B.Valid) (hm : ∀ γ, B.MapsTo B (ρ γ)) :
    UniformLowerEstimate (.shore g hc) b ρ B where
  bound := shore_bound hc b hB hm
  lower {f h} ef sf eh sh hl := by
    change ∀ n, b.Span g p (f n) at sf
    change b.Span g p h at sh
    have := hc.reg.base_connected
    have := (Lub.sound hc).area
    have L := LocalLSC.lower g hc.reg hc.hol hB hm isOpen_univ
    have af : ∀ n, Admissible g ρ (f n) := fun n => ⟨ef n, _, sf n⟩
    have ah : Admissible g ρ h := ⟨eh, _, sh⟩
    have hf n := L.global (ef n) ((af n).lip hc)
    have hh := L.global eh (ah.lip hc)
    have lb : B.bill p h univ ≤ liminf (fun n => B.bill p (f n) univ) atTop := by
      refine L.lower (fun n => (hf n).1) hh.1 ?_ (fun n => (hf n).2) hh.2
      intro K hk ck
      obtain ⟨s,hs⟩ := b.exists_add b g
      refine compact_DCT s ?_ ?_ ck (fun n => L.integrable (hf n).1 hh.1 hk ck)
      · intro n
        rw [← Depth.span_pre hc.reg,
            show gap p (f n) h ∘ p = fun y => dist (f n y) (h y) from
              funext (fun y => L.gap_apply (hf n).1 hh.1 y trivial)]
        exact fun y => ((sf n y).to_dist (sh y)).mono (hs _)
      · intro x
        obtain ⟨y, rfl⟩ := hc.reg.surj x
        simp_rw [fun n => L.gap_apply (hf n).1 hh.1 y trivial]
        simpa using (hl y).dist (tendsto_const_nhds (x := h y))
    have fin {j} (hj : Admissible g ρ j) : B.bill p j univ ≠ ∞ := by
      have := (GridBounds.solvent hc hj).bill B hB.toLocal hm
      exact measure_ne_top _ _
    intro r hr
    rcases lt_or_ge r 0 with hr'|hr'
    · exact .of_forall fun _ => hr'.trans_le ENNReal.toReal_nonneg
    have := ((ENNReal.ofReal_lt_iff_lt_toReal hr' (fin ah)).mpr hr).trans_le lb
    filter_upwards [eventually_lt_of_lt_liminf this] with n hn
    exact (ENNReal.ofReal_lt_iff_lt_toReal hr' (fin (af n))).mp hn

end GeometricPeriods

public theorem CostSemicontinuity.of_prerequisites [Heat.LocalLSC.{u}] [Lub] [GridBounds.{u}]
    [MeshCosts.Still.{0,u}] [MeshCosts.CuspComparison.{u}] : CostSemicontinuity.{u} where
  casts := by
    intro _ _ _ _ _ Ω b _ _ _ _ _ _ _ _ _ _ hB hm
    cases Ω with
    | shore g hc => exact shore_light hc b hB hm
    | stage hp M g q ℓ hM hg hq hℓ => exact stage_light hp M g q ℓ hM hg hq hℓ b hB
  loops := Expo.loops

end OAI.NumberTheory.Transcendence.PeriodBounds.Expo
