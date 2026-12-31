module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Scanner
public import OAI.NumberTheory.Langlands.ScenePack
public import OAI.NumberTheory.Langlands.BUP.Moor

/-!
# Scanner through a sample

Each reading of the packed scanner is lifted through rows.
Bulk is reflected by wet readings.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
open _root_.CategoryTheory DG Filter

set_option autoImplicit false

variable {L : Type} {W : UFrame L}
  {C : L → DGCat.{0}} [∀ i, Stable (C i)]
  (K : BUP W C) (N : L → Metal)
  {Pt : Type} (high : Filter Pt)

structure Radar where
  read (t : Pt) : K.cat.Obj ⥤ (Metal.pack W N).C.Obj
  good : Scanner.Good ⟨Metal.pack W N,Pt,read,high⟩
  wet (t : Pt) (i : L) : (C i).Obj ⥤ (N i).C.Obj
  ferry (t) : K.Ferry (Metal.bup W N) (wet t) (read t)
  tank : (Metal.bup W N).Afloat
  bulk (x : ∀ i, (C i).Obj) :
    (∀ᶠ t in high, (Metal.bup W N).Bulk (fun i => (wet t i).obj (x i))) → K.Bulk x

variable {K N high}

abbrev Radar.scan (r : Radar K N high) : Scanner K.cat :=
  ⟨_,Pt,r.read,high⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Reef
