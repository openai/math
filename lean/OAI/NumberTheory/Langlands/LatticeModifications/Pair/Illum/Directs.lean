module
public import OAI.NumberTheory.Langlands.LatticeModifications.Pair.Matinee
public import OAI.NumberTheory.Langlands.AF.Untri
public import OAI.NumberTheory.Langlands.DG.DGPlay
public import OAI.NumberTheory.Langlands.DG.DMap.DMapExact
public import OAI.NumberTheory.Langlands.TriCat.TriShift

/-! # Registering pointed arrows -/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum

open _root_.CategoryTheory DG
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {C D E : DGCat.{0}} [Stable C] [Stable D] [Stable E]
variable {x : C.triCat.ac} {y : D.triCat.ac} {z : E.triCat.ac}
variable {a : Matinee x y} {b : Matinee y z}
variable {d : C ⟶ D} {e : D ⟶ E}

def Directs (a : Matinee x y) (d : C ⟶ D) : Prop :=
  Nonempty (a.play.untri ≅ d.h)

namespace Directs

lemma over (v : C.triCat.ac) (i : IsoA x v) : Directs (.over i) (𝟙 C) :=
  ⟨(DMap.hId C).symm⟩

lemma seq (h : Directs a d) (g : Directs b e) :
    Directs (a.seq b) (d ≫ e) :=
  ⟨Functor.isoWhiskerRight h.some b.play.untri ≪≫ Functor.isoWhiskerLeft _ g.some ≪≫
    (d.hComp e).symm⟩

lemma shift (h : Directs a d) (X : C.triCat) (j : ℤ) :
    Nonempty (IsoA (a.play (C.triCat.pack (C.triCat.shift X j)))
      (D.triCat.pack (D.triCat.shift (D.triCat.unpack (a.play (C.triCat.pack X))) j))) :=
  ((d.exact.of_iso h.some.symm).shift X j).map acIso

private def unAI {P Q : AF C.triCat.ac D.triCat.ac}
    (i : P.untri ≅ Q.untri) : AI P Q where
  app X := acIso (i.app (C.triCat.unpack X))
  natural h := i.hom.naturality h.untri

lemma turn [IsIso d] (h : Directs a d) :
    ∃ c, Directs c (inv d) ∧ c.Returns a := by
  let p := inv d
  have u : a.play.untri ⋙ p.h ≅ 𝟭 _ :=
    Functor.isoWhiskerRight h.some _ ≪≫ (d.hComp p).symm ≪≫
      eqToIso (congrArg DMap.h (IsIso.hom_inv_id _)) ≪≫ DMap.hId _
  have v : p.h ⋙ a.play.untri ≅ 𝟭 _ :=
    Functor.isoWhiskerLeft _ h.some ≪≫ (p.hComp d).symm ≪≫
      eqToIso (congrArg DMap.h (IsIso.inv_hom_id _)) ≪≫ DMap.hId _
  obtain ⟨i,e⟩ := a.turn (acFunctor p.h) (unAI u) (unAI v)
  exact ⟨⟨acFunctor p.h,i⟩,⟨Iso.refl p.h⟩,e⟩

end Directs

end OAI.NumberTheory.Langlands.LatticeModifications.Pair.Illum
