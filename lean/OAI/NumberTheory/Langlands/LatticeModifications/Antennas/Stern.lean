module

public import OAI.NumberTheory.Langlands.LatticeModifications.Antennas.Wing
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Tour

/-! # Carrier-calibrated fees -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Antennas
open _root_.CategoryTheory DG Emission Supply PIT

open Cache Cache.Freight

variable {K : Ac.{0}} [Tensor K] [Serre.Available.{0}]
variable {I J : Type} {S : Theme I} {T : Theme J}
variable {x : Years K S} {y : Years K T} {U : UFrame I} {V : UFrame J}
variable {F : Face} {m : S.Records} {n : T.Records}
variable {α : house x U F m ⟶ house y V F n}

/-- Chamber carrier relation. -/
abbrev Carriers (α : house x U F m ⟶ house y V F n) :=
  ∀ (v : (net x U F m).Obj) (w : (net y V F n).Obj),
    (α.h.obj ((pos x U F m).obj v) ≅ (pos y V F n).obj w) → Prop

variable {H : Heart} {Z : DGCat.{0}} {g : Scanner Z} {B : Bandstand g H}
variable {a : Flute x U F m g.high H} {b : Flute y V F n g.high H}

variable {L : house x U F m ⟶ Z}

/-- Every legal edge is read by its actual image; ok edges are legal. -/
structure StrictTour (A : Cache.Tour B L a) : Prop where
  legal {v w} (e : Shoot (x.machine m) v w) : a.ok e → (x.garden U F m).Legal e
  reads {v w} (e : (net x U F m).edge v w) :
    A.Reads (v := v) (w := w) A (L.h.map ((pos x U F m).map e)) (a.tube.stroke e.shoot)

/-- Gate fees pass through actual carriers.

Raft aglet-preservation, when needed, is separately requested by
restricting `ok`. -/
structure Stern (c : Carriers α)
    {s : Scanner (house y V F n)} {B : Bandstand s H}
    {a : Flute x U F m s.high H} {b : Flute y V F n s.high H}
    (A : Cache.Tour B α a) (D : Cache.Tour B (𝟙 (house y V F n)) b)
    (g : Tube.Gate a.tube b.tube) : Prop where
  left : StrictTour A
  right : StrictTour D
  fee (v : (net x U F m).Obj) (w : (net y V F n).Obj) (i : a.tube.rate v.val ≅ b.tube.rate w.val) :
    g.allows i →
      ∃ f, c v w f ∧
        A.Reads (v := v) (w := w) D (f.hom ≫ (DMap.objId _ _).inv) i.hom

end OAI.NumberTheory.Langlands.LatticeModifications.Antennas
