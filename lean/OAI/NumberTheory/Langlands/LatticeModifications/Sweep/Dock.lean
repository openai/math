module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Motor
public import OAI.NumberTheory.Langlands.LatticeModifications.Sweep.Sonar

/-!
# Completion of a priced category along with arrows (local seam)
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sweep

open DG _root_.CategoryTheory ArithmeticGeometry.Langlands.Slot UpperHalfPlane

/-- A completion device. -/
structure Dock {C : DGCat.{0}} [Stable C] (P : Price C.triCat) where
  E : DGCat.{0}
  [stable : Stable E]
  q : Drum E
  i : C ⟶ E

attribute [instance] Dock.stable

namespace Dock

variable {C : DGCat.{0}} [Stable C] {P : Price C.triCat}

structure Valid (d : Dock P) : Prop where
  mass (x) : d.q.P.mass (d.i.obj x) = P.mass x
  disp : P.Complete → P.Display d.q.P d.i.h

/-- Complete a category so displays from it can be completed into
commuting squares; similarly for price-bounded gate functors. -/
structure Fits (d : Dock P) : Prop where
  valid : d.Valid
  display {W : DGCat.{0}} [Stable W] {Q : Price W.triCat}
      {f : C ⟶ W} :
    P.Display Q f.h →
    ∃ e : Dock Q, e.Valid ∧
      ∃ g : d.E ⟶ e.E, d.i ≫ g = f ≫ e.i ∧
        d.q.P.Display e.q.P g.h
  spin {W : DGCat.{0}} [Stable W] {Q : Price W.triCat}
      {f : C ⟶ W} {η : ℝ} :
    Spin P Q f.h 3 η →
    ∃ e : Dock Q, e.Valid ∧
      ∃ g : d.E ⟶ e.E, d.i ≫ g = f ≫ e.i ∧
        Spin d.q.P e.q.P g.h 3 η

end Dock

class Docks : Prop where
  build {C : DGCat.{0}} [Stable C] (P : Price C.triCat) :
    ∃ d : Dock P, d.Fits

end OAI.NumberTheory.Langlands.LatticeModifications.Sweep
