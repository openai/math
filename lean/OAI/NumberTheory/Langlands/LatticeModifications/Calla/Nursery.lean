module

public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Seed
public import OAI.NumberTheory.Langlands.LatticeModifications.Calla.Plant.Sprout
public import OAI.NumberTheory.Langlands.LatticeModifications.Moray.Clear

/-!
# Criterion on point jobs, one aggregate plaque
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Calla

open Filigree Wall Supply KH Filter PIT Moray
set_option autoImplicit false
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  [GenericKit.{0}] [VelocityKit.{0}]
  {B : Backdrop} {o : Outpost B} {l : S.Scope o.p}
  {g : Rise l Unit} {y : ℕ → S.QuakeShape}
  {K : Set S.clock.Color} {t : Terrain l y} {f : Face} {j : ℕ}
  {I : Type} {U : UFrame I} {d : Deck U} {u : Face}
  {D : Daylight S} {r : Reservoir} {P : Pantry g}
  {W : WireSys B.N} {turn : W.Emb o.sys}

def Nursery (P : Pantry g) (D : Daylight S) (K : Set S.clock.Color)
    (t : Terrain l y) (f : Face) (j : ℕ) (p : S.FanMap) (turn : W.Emb o.sys) : Prop :=
  ∃ (M : Type) (_ : Countable M) (s : Coffer g M),
    s.Cut (P.L.toll p) P.Y ∧
    ∀ m pose, (s.mint m).onYear t j = some pose →
      let h := cut turn t f j (s.mint m) pose
      h.Nice D (P.rate D K) → h.Sprout D

end OAI.NumberTheory.Langlands.LatticeModifications.Calla
