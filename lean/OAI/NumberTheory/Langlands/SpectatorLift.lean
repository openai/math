module

public import OAI.NumberTheory.Langlands.Recording.Spectator
public import OAI.NumberTheory.Langlands.Backstage.Lift.BackstageMore
import OAI.CategoryTheory.Langlands.AllSplitLast
import OAI.NumberTheory.Langlands.TensorIsomorphisms
import OAI.NumberTheory.Langlands.AcBasic

public section

noncomputable section
namespace OAI.NumberTheory.Langlands
open scoped Ac

variable {C M : Ac.{0}} [Tensor C] {W : Backstage C M}
variable {I J K S : Type} [Finite I] [Finite J] [Finite K] [Finite S]

namespace Backstage

open CategoryTheory.Langlands

variable {Y : I → C} (D : ∀ i, W.Lift (Y i))

@[expose, instance_reducible]
def cellLift (i : I) : W.Lift (tAll Y) :=
  ((D i).pad (tRest Y i)).move (tLast Y i).symm

lemma has_last (i : I) :
    (cellLift D i).Has ((D i).pad (tRest Y i)) (tLast Y i) :=
  (Lift.has_move ..).symm

variable [Abel C] [Abel M]

lemma has_lastWith (hw : W.Good) (i : I) (X : C) :
    ((cellLift D i).pad X).Has ((D i).pad (X ⊗ₒ tRest Y i)) (tLastWith X Y i) :=
  ((has_last D i).pad hw (.refl X)).trans (hw.has_assoc ..).symm

lemma like_pieceLift (hw : W.Good) (i : I) (X : C) :
    (pieceLift X D i).Like ((cellLift D i).pad X) := by
  apply (has_lastWith D hw i X).cancel_right
  rw [IsoA.refl_trans]
  exact (Lift.has_move ..).symm


lemma has_split_inr (hw : W.Good) (e : J ⊕ K ≃ I) (k : K) :
    (cellLift D (e (.inr k))).Has
      ((cellLift (fun k => D (e (.inr k))) k).pad (tAll fun j => Y (e (.inl j))))
      (tAllSplit Y e) := by
  apply (has_lastWith _ hw _ _).cancel_right
  obtain ⟨h, hh⟩ := tAllSplit_last Y e k
  rw [hh]
  exact (has_last D _).trans ((D _).has_refl.pad hw h)

lemma has_split_inl (hw : W.Good) (e : J ⊕ K ≃ I) (j : J) :
    (cellLift D (e (.inl j))).Has
      ((cellLift (fun j => D (e (.inl j))) j).padRight (tAll fun k => Y (e (.inr k))))
      (tAllSplit Y e) := by
  apply (Lift.has_braid _ _).symm.cancel_right
  have hs (X Y : C) : (tBraid Y X).symm = tBraid X Y := IsoA.ext (tBraid_inv ..)
  rw [hs, tAllSplit_braid]
  exact has_split_inr D hw ((Equiv.sumComm ..).trans e) j

end Backstage

namespace Recording.Spectator
open Backstage

variable [Abel C] [Abel M]
variable (hw : W.Good) (X : S → C) {Y : I → C} (D : ∀ i, W.Lift (Y i))
  {e f : J ⊕ K ≃ I} {p : S → Equiv.Perm I} {q : S → Equiv.Perm J}
  (h : ∀ s, Factors e f (p s) (q s))

include hw h

lemma has_inr (k : K) :
    (blockLift X p D (f (.inr k))).Has
      (pieceLift (box X (fun j => Y (e (.inl j)))) (fun k => D (e (.inr k))) k)
      (split e X Y) := by
  apply (like_pieceLift _ hw _ _).symm.post
  refine Lift.Has.trans ?_ (Lift.has_sum_pad hw _ _).symm
  apply Lift.has_sum
  intro s
  rw [← (h s).inr, Equiv.symm_apply_apply]
  apply (like_pieceLift _ hw _ _).pre
  exact ((has_split_inr D hw e k).pad hw (.refl (X s))).trans (hw.has_assoc ..).symm

lemma has_inl (j : J) :
    (blockLift X p D (f (.inl j))).Has
      ((blockLift X q (fun j => D (e (.inl j))) j).padRight (rest e Y))
      (split e X Y) := by
  refine Lift.Has.trans ?_ (Lift.has_distribute_right hw _ _).symm
  apply Lift.has_sum
  intro s
  have he : (p s).symm (f (.inl j)) = e (.inl ((q s).symm j)) := by
    apply (p s).injective
    rw [Equiv.apply_symm_apply, (h s).inl, Equiv.apply_symm_apply]
  rw [he]
  apply (like_pieceLift _ hw _ _).pre
  apply ((like_pieceLift _ hw _ _).symm.padRight hw _).post
  exact ((has_split_inl D hw e _).pad hw (.refl (X s))).trans (Lift.has_assoc_mid hw ..).symm

end Recording.Spectator
end OAI.NumberTheory.Langlands
