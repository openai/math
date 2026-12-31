module

public import OAI.NumberTheory.Langlands.LatticeModifications.CampusConcert
public import OAI.NumberTheory.Langlands.LatticeModifications.Rigorous

/-!
# Raw split of physical capsules

Literally KitRep.stackMul on the Sigil words.
No hypotheses on station or on vocalist.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open CategoryTheory.Langlands


set_option autoImplicit false

open FieldSetup MGL Filter
open scoped _root_.Topology

universe u
variable {F : Type} [Field F] [NumberField F]
  {S : FieldSetup F} {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}
  {I : Type u} {J : Type} {Z : Finset ℕ}

lemma Station.cat_word (r : Station I l y) {A B D : Badges} (h : CatWords A B D) (i : I) :
    CatWords (r.word A i) (r.word B i) (r.word D i) where
  disj := by
    refine Finset.disjoint_left.mpr fun s ha hb =>
      Finset.disjoint_left.mp h.disj (Badges.mem_withZoom.mp ha).1 (Badges.mem_withZoom.mp hb).1
  eq := by rw [← h.eq]; exact (Badges.union_withZoom ..).symm

open scoped Ac

variable [GenericKit.{0}] [VelocityKit.{0}] {K : LabelKit} {R : RateAtlas K}
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]

def Station.bundleMerge (r : Station I l y) (q : Vocalist R p C) (P : Reserve)
    {A B D} (h : CatWords A B D) (i : I) :
    IsoA (r.bundle q.vox P A i ⊗ₒ r.bundle q.vox P B i) (r.bundle q.vox P D i) :=
  q.rep.stackMul (S.chassis.brocade R r.x (r.lens i).layer P) (r.cat_word h i)

end OAI.NumberTheory.Langlands.LatticeModifications
