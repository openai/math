module

public import OAI.CategoryTheory.Langlands.CatRat
public import OAI.NumberTheory.Langlands.LatticeModifications.Studio.Studio
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Print
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.Tariff

/-! # Reading correctness -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open DG _root_.CategoryTheory Probe

namespace Studio

variable {ι : Type} (U : Studio ι)

structure Correct (b : ℕ) : Prop where
  rich : U.test.Rich b
  print (i) : U.test.Print (U.roll.live i) (U.roll.obj i) (U.roll.map i)
  tail (i) : U.test.Tail (U.roll.live i)
  natural : U.roll.Natural

/-- Certified station data on a board. -/
structure Valid (L : Lab ι) (b : ℕ) : Prop extends U.Correct b where
  inside : L.tube ⊆ U.test.cone.tube
  plank : U.Plank L

variable {U} {b : ℕ} {L : Lab ι}

theorem Correct.pre (c : U.Correct b) {G : Graph} (f : Graph.Map G U.seed) :
    (U.pre f).Correct b where
  rich := c.rich
  print _ := c.print _
  tail _ := c.tail _
  natural := fun e => c.natural (f.map e)

theorem Valid.pre (v : U.Valid L b) {G : Graph} (f : Graph.Map G U.seed) :
    (U.pre f).Valid L b := ⟨v.toCorrect.pre f,v.inside,v.plank.pre f⟩

end Studio

namespace Test

variable {ι : Type} (S : Test ι) (C : DGCat.{0})

abbrev observe : (S.Rep C).Obj ⥤ S.Packet ⥤ C.Obj :=
  underlying S.T C ⋙ (Functor.whiskeringLeft ..).obj S.gen

abbrev portrait (M : Metal) : Portrait S.Packet (S.Rep M.C).Obj M.C.Obj where
  high := S.high
  view := S.observe M.C
  ok := M.ok

end Test

namespace Studio

variable {ι : Type} (U : Studio ι) (Y : Mint U.heart)

/-- Realizes seed observations on all live packets. -/
abbrev Draws (g : U.seed.Rep (U.test.Rep Y.metal.C).Obj) :=
  (U.test.portrait Y.metal).Draws (U.roll.post Y.up) g

open scoped ZeroObject in
def shadow : U.seed.Rep (U.test.Rep Y.metal.C).Obj :=
  letI : Nonempty (U.seed.Rep (U.test.Rep Y.metal.C).Obj) :=
    ⟨⟨fun _ => 0,fun _ => 0⟩⟩
  Classical.epsilon (U.Draws Y)

variable (L : Lab ι) (m : Seal.Mode)

open Classical in
/-- Evaluation in any mint. -/
def look : ((U.stage L).sec m).C ⟶ U.test.Rep Y.metal.C :=
  if h : U.test.Feasible Y.metal.C then
    (U.stage L).go m (U.test.venue Y.metal.price h).P.price (U.shadow Y)
  else Classical.ofNonempty

end Studio
end OAI.NumberTheory.Langlands.LatticeModifications
