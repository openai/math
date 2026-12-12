module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatFieldSpace
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.HeatFlow.HeatL2Distance
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.FieldSpace
import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.CoverCosts.LipschitzFields

/-!
# Completeness of the field space

Via MeshCosts.Tuning; includes replacement proofs for SquareFacts.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT MeasureTheory Set Filter Metric
open scoped ENNReal unitInterval Topology

universe u

section
variable
  {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
  {T : Type} [TopologicalSpace T]
  {X : Type u} [MetricSpace X]
  {p : T → S} {g : ConformalMetric S} {ρ : deck p →* (X ≃ᵢ X)} {f h a : T → X}

omit [ChartedSpace ℂ S] [MeasurableSpace S] in
private lemma curtain (hp : Reg p) : MeshCosts.Curtain p := ⟨hp.surj,hp.cover,hp.transitive⟩

private lemma Visible.heard (h : Visible g ρ f) : MeshCosts.Heard g.area ρ f := ⟨h.eqv,h.patch⟩

variable [IsSurface S] [BorelSpace S]

namespace MetricLimits

lemma Visible.gap_meas (hp : Reg p) (hf : Visible g ρ f) (hh : Visible g ρ h) :
    AEStronglyMeasurable (gap p f h) g.area :=
  hf.heard.gap_meas (curtain hp) hh.heard

lemma Visible.gap_dom (hp : Reg p) (hf : Visible g ρ f) (hh : Visible g ρ h)
    {q : S → ℝ} (hi : MemLp q 2 g.area) (hd : ∀ x, gap p f h x ≤ q x) :
    MemLp (gap p f h) 2 g.area :=
  hf.heard.gap_dom (curtain hp) hh.heard hi hd

omit [IsSurface S] [BorelSpace S] [MeasurableSpace S]
    [ChartedSpace ℂ S] [TopologicalSpace S] in
lemma mix_eqv [Space X] (hf : Equivariant ρ f) (hh : Equivariant ρ h) (t : I) :
    Equivariant ρ (fun x => chord (f x) (h x) t) :=
  CoverCosts.chordEquivariant hf hh t

end MetricLimits

variable [ChartedSpace ℂ T] [IsSurface T] [Window.{u}]

private lemma tune (hc : Coast g p) : MeshCosts.Tuning g.area ρ (Square g ρ) :=
  .of_reference (Admissible g ρ) (curtain hc.reg)
    (fun _ h => (adm_square hc.reg.cover.continuous h).visible.heard)
    (Window.integrable hc)
    (fun _ => ⟨fun h => ⟨h.visible.heard,h.reference⟩, fun h => ⟨h.1.eqv,h.1.patch,h.2⟩⟩)

namespace MetricLimits

lemma Square.gap_mem (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) :
    MemLp (gap p f h) 2 g.area :=
  (tune hc).mem hf hh

lemma d₂_eq_zero (hc : Coast g p) (hf : Square g ρ f) (hh : Square g ρ h) :
    d₂ g p f h = 0 ↔ ∀ᵐ x ∂g.area, ∀ y, p y = x → f y = h y :=
  (tune hc).d₂_eq_zero hf hh

lemma d₂_triangle (hc : Coast g p) (hf : Square g ρ f) (ha : Square g ρ a)
    (hh : Square g ρ h) : d₂ g p f h ≤ d₂ g p f a + d₂ g p a h :=
  (tune hc).d₂_triangle hf ha hh

end MetricLimits

end

theorem Fields.of_prerequisites [Window.{u}] : Fields.{u} where
  space ρ hc := by
    have t := tune hc (ρ := ρ)
    obtain ⟨Q,m,c,s,F,surj,d,ch⟩ := t.perform
    exact ⟨{
      Q := Q
      pt := F
      surj := surj
      adm _ := adm_square hc.reg.cover.continuous
      gap_apply _ _ := fun hf hh => gap_apply hc.reg hf.eqv hh.eqv
      integrable _ _ := t.gap_int
      chord_adm _ _ := adm_mix hc.reg
      chord_sq _ _ := t.mix
      dist_pt := d
      pt_eq _ _ := fun hf hh => dist_eq_zero.symm.trans (by rw [d,t.d₂_eq_zero hf hh])
      chord_pt := ch
    }⟩
  patch_iff {S} _ μ {X} _ f := by
    borelize X
    rw [aestronglyMeasurable_iff_aemeasurable_separable]
    refine ⟨fun h => ⟨h.1.nullMeasurable, h.2⟩, fun h => ⟨?_,h.2⟩⟩
    obtain ⟨t,ht,ha⟩ := h.2
    have := ht.secondCountableTopology
    exact h.1.aemeasurable_of_aerange ha

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.Heat
