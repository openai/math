module
public import OAI.NumberTheory.Langlands.AcBasic

/-! # Squares of isomorphisms -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open scoped Ac

set_option backward.isDefEq.lazyProjDelta false


variable {C D : Ac.{0}} {A B X Y R S : C}

/-- Natural square with isomorphisms. -/
abbrev Flip (x : IsoA A X) (y : IsoA B Y) (f : Mor A B) (g : Mor X Y) :=
  f ≫ₐ y.hom = x.hom ≫ₐ g

namespace Flip
variable {x : IsoA A X} {y : IsoA B Y} {f : Mor A B} {g : Mor X Y}

lemma turn (h : Flip x y f g) : Flip x.symm y.symm g f := by
  unfold Flip at *
  rw [IsoA.symm_hom,IsoA.symm_hom,← IsoA.hom_seq_eq_iff,← Mor.seq_assoc,← h]
  simp

lemma next {x' : IsoA X R} {y' : IsoA Y S} {r : Mor R S}
    (h : Flip x y f g) (q : Flip x' y' g r) :
    Flip (x.trans x') (y.trans y') f r := by
  unfold Flip at *
  rw [IsoA.trans_hom,IsoA.trans_hom,← Mor.seq_assoc,h,Mor.seq_assoc,q,Mor.seq_assoc]

lemma map (F : AF C D) (h : Flip x y f g) :
    Flip (F.iso x) (F.iso y) (F.map f) (F.map g) := by
  unfold Flip at *
  exact (F.map_seq ..).symm.trans ((congrArg F.map h).trans (F.map_seq ..))

end Flip


end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
