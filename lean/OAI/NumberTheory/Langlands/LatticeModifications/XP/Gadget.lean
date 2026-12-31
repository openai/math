module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Torches.Bill
public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Halo
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Abacus
public import OAI.NumberTheory.Langlands.LatticeModifications.BP.Path

/-!
# A bare-paid gadget
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.XP

open _root_.CategoryTheory Supply DG PIT Lab Emission

variable {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
  {x : Years K T} {p : ∀ i, Lamp (x i).bench}

abbrev railPath (σ : Type) [Finite σ] : Route σ (Option σ) :=
  Route.ofRat (only ℚ)

namespace Torches

variable [Serre.Available.{0}] (t : Torches x p)
  (U : UFrame I) (F : Face) (a : ℚ) (m : T.Records)
  (b : x.Buttons) (s : ℕ → ℕ) (z : Seal.Mode)

@[instance_reducible]
def gadget : BP.Gadget (x.scene U F m) (wedge F a).cone where
  V := t.venue U F a m z
  g := ((t.scene U F a m).gen z).pre (t.entrance U F a m)
  twins X Y := ∃ v w, t.twins U F a m v w ∧
    ((t.scene U F a m).gen z).obj v = X ∧ ((t.scene U F a m).gen z).obj w = Y

def Backed : Prop := ∃ d, t.Funds U F a m b s d

end Torches
end OAI.NumberTheory.Langlands.LatticeModifications.XP
