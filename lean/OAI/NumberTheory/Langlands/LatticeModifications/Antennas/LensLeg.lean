module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Blade
public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Ring
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.EmissionBare
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Socket

/-! # Lens wing and prerequisites of an aerial lens leg -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open DG _root_.CategoryTheory

open Emission PIT Probe Supply

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {σ : Type} [Fintype σ] {d : σ → ℕ} {s : Lab.Stencil σ F}
variable {α : house x U F m ⟶ house y V F n} {H : Heart}
variable {π : U.Branch V}
variable {P : Projector (x.lot U F m) (y.lot V F n) π}

/-- One axis wing prerequisites across a lens. No dials required here. -/
structure LensLeg (P : Projector (x.lot U F m) (y.lot V F n) π)
    (α : house x U F m ⟶ house y V F n) : Prop where
  emits : P.Emits .direct (x.screen U F m) (y.screen V F n) 1 α
  plug : P.Plugged
  fixture : Cache.Fixture _ (pos x U F m) (x.lot U F m).includeGraph

namespace LensLeg

variable (g : LensLeg P α)

abbrev wing : Wing (net x U F m) (net y V F n) := Blade.wing g.emits.admits

lemma crosses : Crosses α g.wing where
  fixture := g.fixture
  carries := ⟨Blade.carried (eff := F.plainHead.eff)
    (X := (seedsGen (bill x U F m) F.cone).post α.h)
    (Y := seedsGen (bill y V F n) F.cone) g.emits.admits g.emits.carries.some (0 : Idle)⟩
  width _ := rfl

include g

lemma reach : Reach α := g.emits.shows

end LensLeg

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
