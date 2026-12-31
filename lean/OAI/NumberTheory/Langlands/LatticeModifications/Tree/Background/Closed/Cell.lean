module

public import OAI.NumberTheory.Langlands.DG.Cpx
public import OAI.NumberTheory.Langlands.DG.Tri
import OAI.NumberTheory.Langlands.DG.DGCat.ShiftTri
import OAI.NumberTheory.Langlands.DG.Induct

/-!
# Extension induction on nonpositive cells
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background

open _root_.CategoryTheory Limits DG

variable {C : TriCat.{0}}

/-- Closure as needed for trees. -/
structure Closed (p : C → Prop) : Prop where
  zero {X} : IsZero X → p X
  ext {X Y Z} : C.ext X Y Z → p X → p Z → p Y
  susp {X Y} : C.susp X Y → p X → p Y

namespace Closed

lemma iso {p : C → Prop} (h : Closed p) {X Y} (e : X ≅ Y) (pX : p X) : p Y :=
  h.ext ((C.id₁ X).ext.of_iso (.refl _) e (.refl _)) pX (h.zero (isZero_zero C))

lemma comap {p : C → Prop} (h : Closed p)
    {D : TriCat.{0}} {F : D ⥤ C} (f : TriCat.Exact F) :
    Closed (fun X => p (F.obj X)) :=
  ⟨fun z => h.zero (f.isZero z), fun t => h.ext (t.map f), fun s => h.susp (s.map f)⟩

private lemma shift {p : C → Prop} (h : Closed p) {X} (pX : p X) {n} (hn : 0 ≤ n) :
    p (C.shift X n) := by
  induction n, hn using Int.leInduction with
  | base => simpa
  | succ _ _ ih => exact h.susp (C.susp_shift ..) ih

open tw in
private lemma of_cells {D : DGCat.{0}}
    {p : (tw D).triCat → Prop} (h : Closed p) (A : (tw D).Obj)
    (cell : ∀ i, 0 ≤ A.shift i ∧ p (single D (A.term i))) :
    p A := by
  classical
  -- As in tw.induction, except we rotate before applying closure.
  induction A using (measure (fun B : (tw D).Obj => Fintype.card B.idx)).wf.induction with
  | h A ih =>
    rcases isEmpty_or_nonempty A.idx with _ | _
    · exact h.zero (isZero_of_empty _)
    obtain ⟨x, B, e, t, s, f, c, hc⟩ := peel A
    have lt : Fintype.card B.idx < Fintype.card A.idx := by
      rw [Fintype.card_congr e]
      exact Fintype.card_subtype_lt (x := x) (fun h => h rfl)
    have pb := ih B lt fun i => by rw [t, s]; exact cell _
    have tr : (tw D).triCat.ext _ B _ := ⟨_, _, c.tri⟩
    have tri := (tr.of_iso (tw.shift _ _ |>.tri_iso.some) (Iso.refl B)
      (show c.obj ≅ A from eqToIso hc)).rot ((tw D).triCat.susp_shift' _ _)
    exact h.ext tri pb (h.shift (cell x).2 (cell x).1)

lemma complex {D : Type} [Category.{0} D] [Preadditive D] [Linear ℚ D]
    {p : C → Prop} (h : Closed p) {F : (cpx D).Obj ⥤ C}
    (f : TriCat.Exact (C := (cpx D).triCat) F)
    (A : (cpx D).Obj) (cell : ∀ i, 0 ≤ A.shift i ∧ p (F.obj (cpx.single D (A.cell i)))) :
    p (F.obj A) :=
  of_cells (D := lin D) (h.comap f) A cell

end Closed

end OAI.NumberTheory.Langlands.LatticeModifications.Tree.Background
