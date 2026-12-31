module
public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Obligation
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff

/-! # Receipt square of a draft at an active packet -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Peak PIT Supply Lab Wall Rees
variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x y : Pod S M}
open DG _root_.CategoryTheory Cache Kiosk

variable {H : Heart} {K : Type} {w : Kiosk M} {A : Mint H} {b : Bourse x y H K}
variable {px : Deck x} {py : Deck y} {c j : ℚ}

variable {i : Peak.Side} {d : Deck (passive x y i)}

def betaRow (b : Bourse x y H K) (j : ℚ) (a : Bracket x y) :
    Row K H.C where
  src := b.base.obj a
  tgt := (b.delta j).obj a
  cash k := b.beta j k a

variable {s : w.Source A b.base c i d} (o : Oxygen A b j s)
variable (a : (w.rack x y c i d).trip)

-- Composite definitional equalities.
set_option backward.isDefEq.lazyProjDelta false

theorem draft_agrees (k : K) :
    ((active x y i).test.atPacket _ a.x).h.map ((o.beta k).app a.s) ≫
      (o.receipt.iso a).hom =
      (s.receipt.iso a).hom ≫ A.up.map (b.beta j k (packet a)) := by
  have eq := ((active x y i).test.curtain.view_app
    (D := A.metal.C) ((o.beta k).app a.s) a.x)
  rw [show ((active x y i).test.atPacket _ a.x).h.map ((o.beta k).app a.s) = _ from eq.symm]
  exact o.agrees k a

def draftReceipt :
    ((draft o).app a.s).map ((active x y i).test.atPacket _ a.x).h ≅
      (betaRow b j (packet a)).map A.up :=
  Row.isoMk (s.receipt.iso a) (o.receipt.iso a) (draft_agrees o a)

end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
