module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Outing
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna.Skaters.Glacier

/-! Outing through cold credit. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna

open Terrain Supply Rates Wall Drift _root_.Filter _root_.Topology EN

variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {B : Backdrop} {b : Col} {f : Face} {t : Tuner}
  [GenericKit.{0}] [VelocityKit.{0}]
  {a a' : Antenna S B b f t}


lemma Ballet.skaters [HaveLocale] (ball : a.Ballet a') : a.Skaters a' := by
  intro R apart z μ hμ
  obtain ⟨W₀,doAll⟩ := ball.outing apart z μ hμ
  refine ⟨W₀,?_⟩
  intro D large wear wear' T V space k foot
  obtain ⟨G,good,out⟩ := doAll large wear wear' T space k foot
  refine ⟨G,good,?_⟩
  intro P watch d' W hw
  refine out.mono ?_
  rintro u ⟨δ,hδ,run⟩
  refine ⟨δ,hδ,?_⟩
  filter_upwards [run W hw,watch] with i go w
  obtain ⟨c,on,showing⟩ := w
  intro R pl star
  exact go c on _ showing R ⟨⟨_,pl⟩,star⟩ W (T.skip k μ) (by simp [Tray.skip])

end OAI.NumberTheory.Langlands.LatticeModifications.Point.Antenna
