module

public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear

/-!
# One price ribbon across faces and belts
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Moray

open Filigree Wall Supply KH Filter Emission PIT
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  [Serre.Available.{0}] {D : Daylight S} {r : Reservoir} {c : Census}
  {P : Pantry g}

/-- For a given terrain, a single ribbon earns clearance at each cove.
Use `Pantry.Clear.ahead` (each way) to compare with any other
cleared ribbon at the same gate. See `Cove.exists_cove` to
find a belt K if enlarging a unary palette. -/
lemma Pantry.Valid.serves (h : P.Valid r) (w : Fuel D r c o l)
    (t : Terrain l y) (v : S.FanMap) :
    ∃ op : Ribbon o S, ∀ {K f j}, Cove g K t f j → P.Clear D r K t f j v op := by
  obtain ⟨b, _, serve⟩ := w.oriel.sells _ (w.sound h v)
  refine ⟨b t, fun {K f j} cove => ?_⟩
  have gate : P.Gate r K t f j := ⟨cove,h⟩
  exact ⟨gate, fun age => serve (gate.campaign w age v)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Moray
