module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal.Meld
public import OAI.NumberTheory.Langlands.LatticeModifications.WidenBasic
import OAI.NumberTheory.Langlands.TriCat.CuffAPI

/-!
# Banding transport along signal-carried systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal

open _root_.CategoryTheory DG Widen

variable {G H : Graph} {D : DGCat.{0}} [Stable D] {S T : Signal G H}
    {X X' : G.Rep D.Obj} {Y Y' : H.Rep D.Obj}

lemma Meld.banded (h : S.Meld T) (a : S.Carry X Y) (b : T.Carry X' Y') (k : Banded Y Y') :
    Banded X X' := by
  obtain ⟨sv, sp, sd, sn⟩ := S
  obtain ⟨tv, tp, td, tn⟩ := T
  have : sv = tv := funext h.obj
  subst tv
  let S : Signal G H := ⟨sv, sp, sd, sn⟩
  let T : Signal G H := ⟨sv, tp, td, tn⟩
  change S.Meld T at h
  change S.Carry X Y at a
  change T.Carry X' Y' at b
  obtain ⟨q, k⟩ := k
  let u i := (a.iso i).hom ≫ q.app (S.v i) ≫ (b.iso i).inv
  refine ⟨⟨u, ?_⟩, fun i => (k (S.v i)).of_iso (a.iso i).symm (b.iso i).symm ?_⟩
  · intro i j e
    obtain ⟨p,r,d,n⟩ := h.arrow e
    have sm : S.peg Y' e p = T.peg Y' e r := by unfold peg; rw [eq_of_heq d]
    have hb : S.peg Y' e p ≫ (b.iso i).inv ≫ X'.map e ≫ (b.iso j).hom =
        Y'.map (S.num e p) := by rw [sm, eq_of_heq n]; exact b.commute e r
    have peg : S.peg Y e p ≫ q.app (S.v i) = q.app (S.v i) ≫ S.peg Y' e p := by
      unfold Signal.peg
      cases S.den e p with
      | none => simp
      | some _ => exact q.naturality _
    have := a.isIso e p
    rw [← cancel_mono (b.iso j).hom, ← cancel_epi (a.iso i).inv, ← cancel_epi (S.peg Y e p)]
    have aux := q.naturality (S.num e p)
    rw [← a.commute, ← hb] at aux
    simpa [u, reassoc_of% peg] using aux
  · change q.app (S.v i) ≫ _ = _ ≫ u i
    simp [u]

lemma Full.banded (h : S.Full) (a : S.Carry X Y) (b : S.Carry X' Y') (k : Banded Y Y') :
    Banded X X' :=
  h.meld.banded a b k

end OAI.NumberTheory.Langlands.LatticeModifications.Emission.Signal
