module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cleaver.Bill

/-! # Cleft certification of the paired static transaction -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cleaver

open Peak PIT Supply Lab Wall Rees
variable {r : Roster} {S : Shape r}
  {I : Type} {M : Machine I} {x y : Pod S M}
open DG _root_.CategoryTheory Cache Kiosk

variable {H : Heart} {K : Type} {w : Kiosk M} {A : Mint H} {b : Bourse x y H K}

set_option backward.isDefEq.respectTransparency.types false in
/-- Paired oxygen lanes. -/
structure Twins (w : Kiosk M) (A : Mint H) (b : Bourse x y H K) (c j : ℚ)
    (px : Deck x) (py : Deck y) where
  left : w.Source A b.base c .Y px
  right : w.Source A b.base c .X py
  lpays : Pays b left
  rpays : Pays b right
  lox : Oxygen A b j left
  rox : Oxygen A b j right

variable {X Y : DGCat.{0}} {px : Deck x} {py : Deck y} {c j : ℚ}

/-- Using a stencil, not necessarily controlling the source in the S lane. -/
def Twins.SGamma (u : Twins w A b c j px py)
    (gy : Enh (y.test.Rep A.metal.C) Y)
    (g : Enh (cpx w.Seed) (Probe.shape ℚ px.d ⤇ Y)) :=
  Nonempty (g ≅ (gy.post _).comp u.lox.pack)


/-- At a static Y packet in the T lane. -/
def Twins.TGamma (u : Twins w A b c j px py)
    (gx : Enh (x.test.Rep A.metal.C) X)
    (a : py.Line) (g : Nick K (cpx w.Seed) X) :=
  ∃ t : Bets w x K A,
    Nonempty (t.tgt ≅ sectionAt (w := w) (x := x) (y := y) (i := .X) (c := c) (d := py)
      A.metal.C u.rox.pack a) ∧
    Nonempty (Bill b c j (py.f.obj a) t) ∧ Nonempty (g ≅ t.post gx)


end OAI.NumberTheory.Langlands.LatticeModifications.Cleaver
