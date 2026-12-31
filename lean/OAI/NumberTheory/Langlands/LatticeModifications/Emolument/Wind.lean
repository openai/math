module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Relief
public import OAI.NumberTheory.Langlands.LatticeModifications.Emolument.Rotation
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Edict.Breeze

/-! # Wind on articles -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emolument

open _root_.CategoryTheory DG Test

set_option backward.isDefEq.lazyProjDelta false

attribute [local irreducible] DGCat.instCategoryObj DGCat.instPreadditiveObj

open PIT
variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
  {e : Edict M D ι} (h : e.Bends)

abbrev stage (e : Edict M D ι) := e.program.test
abbrev Gallery (e : Edict M D ι) (C : DGCat.{0}) :=
  Enh (lin (stage e).Packet) C

/-- Arithmetic wind in the direction of relief. -/
abbrev blower (d : D) := h.up (-d)
abbrev breeze (d : D) := (blower h d).lin

private lemma up_id {S : Test ι} (u : S.Up S) (e : u.f = 𝟭 _) :
    u.lin = (lin S.Packet).eta := by
  rcases u with ⟨f,_⟩
  obtain rfl : f = _ := e
  exact Strict.id_enh _

private lemma up_comp {S : Test ι} (u v w : S.Up S) (e : w.f = v.f ⋙ u.f) :
    w.lin = u.lin.comp v.lin := by
  rcases w with ⟨f,_⟩
  obtain rfl : f = _ := e
  exact Strict.comp_enh (lin.map u.f) (lin.map v.f)

lemma breeze_zero : breeze h 0 = (lin (stage e).Packet).eta := by
  apply up_id
  change h.toLeans.wind _ = _
  rw [neg_zero, h.toLeans.wind_zero]
  rfl

lemma breeze_add (d d') :
    breeze h (d+d') = (breeze h d).comp (breeze h d') := by
  apply up_comp
  change h.toLeans.wind _ = _
  rw [neg_add_rev, h.toLeans.wind_add]
  rfl

variable (C : DGCat.{0})

abbrev wind (d : D) := spin C (breeze h d)

lemma wind_zero : wind h C 0 = 𝟭 _ := by
  rw [wind,breeze_zero,spin_unit]

lemma wind_add (d d') : wind h C (d+d') = wind h C d ⋙ wind h C d' := by
  rw [wind, breeze_add, spin_comp]

section
open Functor
variable {A B : Type*} [Category* A] [Category* B] (R : A ⥤ B) [R.Full] [R.Faithful]
  {G G' : A ⥤ A} {F F' : B ⥤ B}

private def undo (i : G ⋙ R ≅ R ⋙ F) (j : G' ⋙ R ≅ R ⋙ F') (h : F ⋙ F' = 𝟭 _) :
    G ⋙ G' ≅ 𝟭 _ :=
  ((whiskeringRight ..).obj R).preimageIso
    (associator .. ≪≫ isoWhiskerLeft _ j ≪≫ (associator ..).symm ≪≫
    isoWhiskerRight i _ ≪≫ associator .. ≪≫
    isoWhiskerLeft R (eqToIso h) ≪≫ rightUnitor _ ≪≫ (leftUnitor _).symm)

private lemma equivalence (i : G ⋙ R ≅ R ⋙ F) (j : G' ⋙ R ≅ R ⋙ F')
    (h : F ⋙ F' = 𝟭 _) (k : F' ⋙ F = 𝟭 _) :
    G.IsEquivalence :=
  IsEquivalence.mk' _ (undo R i j h).symm (undo R j i k)
end

variable [PushLaw] [(restrict (stage e) C).Full] [(restrict (stage e) C).Faithful]

lemma turn_blow (d) : (turn C (blower h d)).IsEquivalence :=
  equivalence (restrict (stage e) C)
    (turn_whirl C (blower h d)).some (turn_whirl C (blower h (-d))).some
    (show wind h C d ⋙ wind h C (-d) = _ by rw [← wind_add, add_neg_cancel, wind_zero])
    (show wind h C (-d) ⋙ wind h C d = _ by rw [← wind_add, neg_add_cancel, wind_zero])

lemma marker_equivalence {d} (eff : e.head.eff d) :
    ((h.push eff).mark C).h.IsEquivalence := by
  rw [mark_functor]
  exact turn_blow h C d

end OAI.NumberTheory.Langlands.LatticeModifications.Emolument
