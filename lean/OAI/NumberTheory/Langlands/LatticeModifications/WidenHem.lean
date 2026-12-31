module

public import OAI.NumberTheory.Langlands.LatticeModifications.WidenPin
public import OAI.NumberTheory.Langlands.DG.Graph.Dap
import OAI.NumberTheory.Langlands.TriCat.CuffAPI

/-!
# Single-step bandings
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Widen

open CategoryTheory Limits DG TriCat Graph
open scoped ZeroObject

variable {G H : Graph} {D : DGCat.{0}} [Stable D]
    {X Y : G.Rep D.Obj}

/-- A single cuff suffices at each vertex. -/
def Hem (X Y : G.Rep D.Obj) : Prop :=
  ∃ q : X ⟶ Y, ∀ i, Cuffed (C := D.triCat) (q.app i)

lemma Pinned.hem {q : X ⟶ Y} (k : Pinned q) : Hem X Y := by
  refine ⟨q, fun i => ?_⟩
  obtain ⟨_, h⟩ := k i
  exact h.cuffed

lemma _root_.OAI.NumberTheory.Langlands.LatticeModifications.Bedplate.Widening.hem {ι : Type} {L : Lab ι} {S T : Bedplate L G}
    {r : ℝ} {θ : S.C ⟶ T.C} (h : S.Widening T r θ) : Hem T.gen (S.gen.post θ.h) := by
  obtain ⟨_, k⟩ := h.pinned
  exact k.hem

namespace Hem

lemma banded (h : Hem X Y) : Banded X Y := by
  obtain ⟨q, k⟩ := h
  exact ⟨q, fun i => (k i).chain⟩

lemma of_iso (h : Hem X Y) {X' Y'} (i : X ≅ X') (j : Y ≅ Y') : Hem X' Y' := by
  obtain ⟨q, k⟩ := h
  refine ⟨i.inv ≫ q ≫ j.hom, fun v => (k v).of_iso (Rep.isoAt i v) (Rep.isoAt j v) ?_⟩
  exact congrArg (fun f : X ⟶ Y' => f.app v) (i.hom_inv_id_assoc (q ≫ j.hom)).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma fill (h : Hem X Y) (f : H.Dap G) : Hem (f.fill X) (f.fill Y) := by
  obtain ⟨q, k⟩ := h
  have aux v : ∃ u : (f.fill X).obj v ⟶ (f.fill Y).obj v,
      Cuffed (C := D.triCat) u ∧ ∀ a, u ≫ (f.iso Y v a).hom =
        (f.iso X v a).hom ≫ q.app (f.obj v a) := by
    by_cases a : f.ok v
    · let i := f.iso X v a
      let j := f.iso Y v a
      exact ⟨i.hom ≫ q.app _ ≫ j.inv, (k _).of_iso i.symm j.symm (by simp),
        fun _ => by change _ ≫ j.hom = _; simp [i]⟩
    · let i : (f.fill X).obj v ≅ (f.fill Y).obj v :=
        eqToIso (by simp [Dap.fill, Dap.fillObj, a])
      exact ⟨i.hom, (Cuff.iso (C := D.triCat) i).cuffed, fun b => (a b).elim⟩
  choose u hu he using aux
  refine ⟨⟨u, ?_⟩, hu⟩
  intro v w e
  by_cases a : f.ok v ∧ f.ok w ∧ f.has e
  · obtain ⟨b,c,d⟩ := a
    rw [← cancel_mono (f.iso Y w c).hom, Category.assoc, he w c, ← Category.assoc,
      f.nat _ _ d b c, Category.assoc, q.naturality]
    symm
    rw [Category.assoc, f.nat _ _ d b c, ← Category.assoc, he, Category.assoc]
  · simp [Dap.fill, a]

end Hem

end OAI.NumberTheory.Langlands.LatticeModifications.Widen
