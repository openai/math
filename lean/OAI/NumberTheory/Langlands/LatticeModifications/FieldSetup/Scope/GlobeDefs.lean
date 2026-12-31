module

public import OAI.NumberTheory.Langlands.Plaque.Geo.Sandwich
public import OAI.NumberTheory.Langlands.LatticeModifications.Locale
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Setting.Tracer
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Choice of label algebra on the product label space (Pressure)

Bundle plaques and canonical trace. The plaque algebra can go beyond
the ordinary Borel regime, but plaques still have null boundary.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
open MGL Wall _root_.MeasureTheory

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} (l : S.Scope p) (B : Type) [Fintype B] [DecidableEq B]

local notation "G" => l.geometry.pi B
local notation "D" => B → AutoSpace S.n F

abbrev SlotPlaques :=
  letI := (l.setting B).action
  Plaques (l.roster B).JAll D

abbrev SlotPlaques.setting (P : l.SlotPlaques B) : Setting (l.roster B) :=
  { l.setting B with plaques := P }

structure Globe where
  plaques : l.SlotPlaques B
  sandwich [HaveLocale] :
    letI := (l.setting B).action
    (G).Sandwich plaques
  «trace» : (SlotPlaques.setting l B plaques).Trace
  trace_apply [HaveLocale] (f) :
    letI := (l.setting B).action
    «trace» f = ∫ d, f (plaques.diagram d) ∂(G).μ

variable {l B}

abbrev Globe.setting (g : l.Globe B) : Setting (l.roster B) :=
  SlotPlaques.setting l B g.plaques

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
