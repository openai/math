module

public import Mathlib.CategoryTheory.Functor.OfSequence
public import OAI.NumberTheory.Langlands.DG.DGSeq

/-!
# Stepwise constructions on sequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Shuttle

open CategoryTheory DG


abbrev stride (n : ℕ) : n ⟶ n+1 :=
  homOfLE (Nat.le_succ n)

variable {D : DGCat.{0}}

/-- Underlying chain of a sequence. -/
def belt (X : Diag seq D) : ℕ ⥤ D.Obj :=
  Functor.ofSequence X.step

lemma belt_stride (X : Diag seq D) (n : ℕ) :
    (belt X).map (stride n) = X.step n :=
  Functor.ofSequence_map_homOfLE_succ ..

def beltMap {X Y : Diag seq D} (f : X ⟶ Y) : belt X ⟶ belt Y :=
  NatTrans.ofSequence (atV f) (fun i => by rw [belt_stride,belt_stride]; exact seq.naturality _ _)

def spoil (K : ℕ ⥤ D.Obj) : Diag seq D :=
  seq.mk K.obj (fun i => K.map (stride i))

lemma spoil_step (K : ℕ ⥤ D.Obj) (n : ℕ) :
    (spoil K).step n = K.map (stride n) :=
  seq.mk_step ..

lemma spoil_surj {K : ℕ ⥤ D.Obj} {X : Diag seq D} (f : K ⟶ belt X) :
    ∃ k : spoil K ⟶ X, ∀ i, atV k i = f.app i :=
  seq.full _ _ _ (fun i => by rw [spoil_step, ← belt_stride]; exact f.naturality _)

end OAI.NumberTheory.Langlands.LatticeModifications.Shuttle
