module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Reed.ReedAction

/-!
# A blank scan for any palette
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

namespace Lamp.Blank

open Shape _root_.CategoryTheory AG

variable {R : Roster} {S : Shape R} {l : ℕ} {A : R.Alg}
  {Z : Space R.k} {f : Z ⟶ S.atlas l}
  (P : (S.gd l).Action f) (h : Colorable f) {α : Type}

private def paper (x : S.atlas l A) : Coloring f (Option α) A where
  base := x
  color _ _ _ _ := none
  lc _ _ _ := .const _
  naturality _ _ _ _ _ := rfl

private def white (h : Colorable f) (x : S.atlas l A) : palette f α A :=
  palette.write h (paper x) (by
    intro _ _ _ _ _ _ _ ha
    exact (ha rfl).elim)

private lemma read (x : S.atlas l A) :
    palette.read (white (α := α) h x) = paper x := palette.read_write ..

private lemma over (x : S.atlas l A) :
    (palette.proj f α).app (white h x) = x := congrArg Coloring.base (read h x)

private lemma act (x : S.atlas l A) {a : S.Actor l A} (ha : a.Fits 0) :
    (Reed.palette P α).act.act a (white h x) ha = white h (ha.act x) := by
  refine palette.read_injective ?_
  let m : (S.gd l).arr A := ⟨(palette.proj f α).app (white h x), a, ha⟩
  have e : (S.gd l).src.app m = x := over h x
  rw [read]
  refine Eq.trans (palette.read_act P m _ rfl) ?_
  refine Eq.trans (Coloring.act_congr P (read h x) (h' := e)) ?_
  refine Coloring.act_eq _ _ _ _ _ ?_ (fun _ _ _ _ _ _ => rfl)
  exact congrArg ha.act e.symm

private lemma natural {B : R.Alg} (φ : A ⟶ B) (x : S.atlas l A) :
    (palette f α).map φ (white h x) = white h ((S.atlas l).map φ x) := by
  refine palette.read_injective ?_
  rw [palette.read_map,read,read]
  rfl

include h

theorem nonempty (D : Setting R) :
    Nonempty (Scan D (Reed.palette P α)) := by
  exact ⟨{
    pick := fun x _ => white h ((S.forget le_top).app x.x)
    base := fun x _ => over (α := α) h ((S.forget le_top).app x.x)
    map := fun φ x _ => (natural (α := α) h φ _).trans
      (congrArg (white h) ((S.forget le_top).naturality φ x.x).symm)
    reframe := fun x _ _ ha =>
      (act (α := α) P h _ (ha.lower le_top)).trans
        (congrArg (white h) (ha.forget_act le_top x.x).symm)
    shift := fun _ _ _ => rfl
    lc := by intro _ _ _ _; exact isOpen_iff_forall_mem_open.mpr (fun _ hy =>
      ⟨Set.univ,fun _ _ => hy,isOpen_univ, trivial⟩)
  }⟩

end Lamp.Blank

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
