module

public import OAI.NumberTheory.Langlands.Recording.Console.Loom
import OAI.NumberTheory.Langlands.Length.LengthBasic

/-! Packing two auxiliaries after a boost. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Recording.Console

open scoped Ac

variable {I : Type} {C : Ac.{0}} [Tensor C] [Abel C] [Measured C]
    [TensorMeasured C] [Flex C]

open Loom

private theorem fit {X Y A : C} {N : ℕ} (hx : len C X ≤ N * len C A)
    (hy : len C Y ≤ N * len C A) :
    let P := (pins C (Fin (2*N+1))).obj
    ∃ T : C, 0 < len C T ∧
      (∃ (i : Mor (X ⊗ₒ T) ((A ⊗ₒ T) ⊗ₒ P)), ∃ r, i ≫ₐ r = aid _) ∧
      (∃ (i : Mor (Y ⊗ₒ T) ((A ⊗ₒ T) ⊗ₒ P)), ∃ r, i ≫ₐ r = aid _) := by
  intro P
  have b : len C (bip X Y) ≤ len C (A ⊗ₒ P) := by
    unfold P
    rw [len_tObj,copylen,Nat.card_fin,len_tUnit,Length.bip]
    push_cast
    linarith only [hx,hy,(len C).nonneg A]
  obtain ⟨T,f,pos,h⟩ := Flex.embed _ _ b
  let e := ((tAssoc A P T).trans ((IsoA.refl A).tensor (tBraid P T))).trans
    (tAssoc A T P).symm
  obtain ⟨r,l⟩ := Flex.retract _ h
  have w {M} (i : Mor M (bip X Y)) (p) (k : i ≫ₐ p = aid _) :
      ∃ (j : Mor (M ⊗ₒ T) ((A ⊗ₒ T) ⊗ₒ P)), ∃ r, j ≫ₐ r = aid _ := by
    refine ⟨(i ▷ₐ T) ≫ₐ f ≫ₐ e.hom, e.inv ≫ₐ r ≫ₐ (p ▷ₐ T),?_⟩
    simp
    rw [← Mor.seq_assoc f,l,Mor.aid_seq,tMap_seq_tMap,k,Mor.aid_seq,tMap_aid]
  exact ⟨T,pos,w bip.inl bip.fst (by simp),w bip.inr bip.snd (by simp)⟩

theorem windup {X Y A : Room I C} {N : ℕ}
    (hx : A.Fits X N) (hy : A.Fits Y N) :
    let J := Fin (2*N+1)
    ∃ W : Room I C, W.Pos ∧
      Nonempty (Harness (join X W) (space (join A W) J)) ∧
      Nonempty (Harness (join Y W) (space (join A W) J)) := by
  intro J
  choose L p x y using fun i => fit (hx.1 i) (hy.1 i)
  choose R q z w using fun i => fit (hx.2 i) (hy.2 i)
  refine ⟨⟨L,R⟩,⟨p,q⟩,?_,?_⟩
  · choose a b c using x
    choose d e f using z
    exact ⟨⟨a,d,b,e,c,f⟩⟩
  · choose a b c using y
    choose d e f using w
    exact ⟨⟨a,d,b,e,c,f⟩⟩

end OAI.NumberTheory.Langlands.Recording.Console
