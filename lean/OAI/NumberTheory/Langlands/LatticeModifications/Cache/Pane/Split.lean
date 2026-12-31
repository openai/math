module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Preadditive
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face

/-! Steps suffice on the hot pad, since raw arrows are zero or caught shoots,
and every tester arrow comes from a Go witness. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type}
    {t : Trolley h M}

lemma split (hh : Shuttle.Hinged h.hedgeX (x.viewer m))
    {a b : Gilt t} (u : a ⟶ b) : u.s = 0 ∨ ∃ g : Shift a b, g.hom = u := by
  rcases hh.split u.s with h | ⟨e, he⟩
  · exact .inl h
  exact .inr ⟨⟨e, _, h.program.go_rep u.x⟩, Pad.hom_ext he (h.program.arrow_rep _)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
open _root_.CategoryTheory DG Rees

variable {A M : Type} [SmallCategory A] [Preadditive A] [Linear ℚ A]
    {D C : DGCat.{0}}
    (r : Aisle A) (a : Nick M (cpx A) (r.K ⤇ D))

attribute [local irreducible] Rees.Aisle.glance

lemma panel_good : (Row.pack (panel r a)).Both r.Possible :=
  ⟨⟨a.src, ⟨.refl _⟩⟩, a.tgt, ⟨.refl _⟩⟩

lemma panel_bi : Pad.Bi (panel r a) :=
  ⟨fun s => row_additive _
    ((panel_good r a).1.bi.row s) ((panel_good r a).2.bi.row s),
    fun x => row_additive _
      ((panel_good r a).1.bi.col x) ((panel_good r a).2.bi.col x)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
