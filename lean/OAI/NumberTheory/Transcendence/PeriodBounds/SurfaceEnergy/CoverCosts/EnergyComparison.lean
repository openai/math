module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.CoverEnergy
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.EnergyRules
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.MeasureComparison
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.DiskEnergy.SurfaceCalculus
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DiskStretch

/-!
# Comparing bills under covers

A density on base S in lifts to U. A finite intermediate
cover T. Compare bills between S and T. Including if the
field descends to T and its bill reads that descended field
directly. No compactness assumptions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts
open SurfaceMetric Set Filter Metric MeasureTheory
open scoped Topology NNReal ENNReal

universe u

theorem glass : Glass.{u} := by
  constructor
  intro U _ _ _ S _ _ _ _ _ T _ _ _ _ _ p q b X _ B f hq hs hb he d hd hc hp
  have h : HasPaste B.cost q f (B.bill q f) :=
    (hasPaste_iff_tints.mpr (hp.tints.lift hq hb he)).paste
  have e := h.tints.map_degree hp.tints hq hs hb he (Eventually.of_forall hc)
  have eu : B.bill q f univ = (d:ℝ≥0∞) * B.bill p f univ := by
    simpa [Measure.map_apply hb.continuous.measurable MeasurableSet.univ] using
      congrArg (fun μ => μ univ) e
  have div : B.bill p f univ = B.bill q f univ / d := by
    rw [eu, mul_comm, mul_div_assoc, ENNReal.div_self (by positivity) (by simp), mul_one]
  refine ⟨h, div, ?_⟩
  rw [Form.J, Form.J, div, ENNReal.toReal_div, ENNReal.toReal_natCast]

theorem Glass.of_prerequisites : Glass.{u} := glass

theorem Glass.descend
    {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U]
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    [MeasurableSpace S] [BorelSpace S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    [MeasurableSpace T] [BorelSpace T]
    {p : U → S} {q : U → T} {b : T → S}
    {X : Type u} [MetricSpace X]
    {B : Form X} {f : U → X}
    (hq : IsLocalHomeomorph q) (hs : Function.Surjective q)
    (hb : IsLocalHomeomorph b) (he : p = b ∘ q)
    {d : ℕ} (hd : 0 < d) (hc : ∀ x, (b ⁻¹' {x}).encard = d)
    (hp : HasPaste B.cost p f (B.bill p f))
    (hol_q : Hol q)
    (F : T → X) (hf : f = F ∘ q)
    (hF : HasPaste B.cost id F (B.bill id F)) :
    B.bill p f univ = B.bill id F univ / d ∧ B.J p f = B.J id F / d := by
  have := glass.{u}
  obtain ⟨ha, he₁, he₂⟩ := Glass.divide hq hs hb he hd hc hp
  have e : B.bill q f = B.bill id F := by
    apply ha.tints.unique _ hq hs
    apply hF.tints.pull hq hol_q rfl
    intro c d he _
    exact Eventually.of_forall fun z => by simp [pasteDye, hf, he, Function.comp_assoc]
  rw [e] at he₁
  exact ⟨he₁, by rw [he₂]; simp [Form.J, e]⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy

open SurfaceMetric Filter Metric

/-- Lipschitz descent along covers (for fields reading bills). -/
theorem Lip.descend
    {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
    {T : Type} [TopologicalSpace T] [ChartedSpace ℂ T] [IsSurface T]
    {p : T → S}
    {X : Type*} [PseudoMetricSpace X] {f : S → X}
    (h : Lip (f ∘ p)) (hp : Hol p) (hq : IsLocalHomeomorph p) (hs : Function.Surjective p) :
    Lip f := by
  intro c z hz
  obtain ⟨x, hx⟩ := hs (c z)
  obtain ⟨a, ha, rfl⟩ := Tile.exists_center x
  obtain ⟨d, hd, hz', -⟩ := a.exists_post hp hq ha
  have e : c z = d 0 := by rw [hd, ← hx]; rfl
  obtain ⟨K, s, hn, hl⟩ := h.exists_local a ha
  rw [Function.comp_assoc, ← hd] at hl
  obtain ⟨C, t, ht, hf⟩ := hold_of_tile d (c.hol hz) (e.symm ▸ d.map_source hz')
    (by rw [e, d.left_inv hz']; exact hn) hl.holderOnWith
  exact ⟨C, t, mem_nhdsWithin_of_mem_nhds ht, holderOnWith_one.mp hf⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy
