module

import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Dance
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Spinner
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Wealth
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.MarkBase
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Node

/-!
# Playing a paid insertion

Use Spin at zero-fee augmentation. Compare signed endpoints. The addition
depends only on the inserted symbols (not ambient station or signed usage),
so it can be used in different stations e.g. before and after inserting a
peer.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

namespace Playbill
open PIT Supply Filter
open scoped Ac

variable {I : Type} {M : Machine I} {s : Station I} {L : Lamps M}
  {A D W : I → Tokens} {x : Qty} {m : I → Marker} {B : Kite.Provider M}

section

variable (z : Augments s.U m W A D) (d : Node s x D m)
include z d

lemma fits : PIT.Fits s A m W := by
  refine ⟨z.2.mono fun _ e => e.disj, ?_⟩
  filter_upwards [d.marked,z.2,z.1.keep] with i e c a
  intro t ht
  exact e.1.before t (Finset.mem_sdiff.mpr ⟨c.right ht, fun k =>
    Finset.disjoint_left.mp c.disj (a k) ht⟩)

lemma credit {g : Coins M W} (mint : ∀ i, Mint M i (W i) (g i)) :
    Credit s g := by
  have sub := z.2.mono fun _ e => e.right
  refine ⟨d.allowed.mono sub,d.spare.mono sub,?_,.of_forall mint⟩
  filter_upwards [z.1.width,z.2] with i e c
  rw [← c.eq, Tokens.width_union c.disj] at e
  exact (add_eq_left.mp e.symm)

lemma union_node : Node s x (fun i => A i ∪ W i) m :=
  Part.node {
    subset := z.2.mono fun _ e => le_of_eq e.eq
    width := z.2.mono fun _ e => congrArg _ e.eq
    keep := z.1.keep.mono fun _ h => h.trans Finset.subset_union_left
  } d

end

variable {g : Coins M W} {d : Addition M W}
  (k : Anchor s L B)
  (mint : ∀ i, Mint M i (W i) (g i))
  (ex : ∀ i, Exposes (g i) (d.val i))
  (z : Augments s.U m W A D)
  (n : Node s x D m)

include k mint ex z n

/-- As in the vacancy part of `Spin.exposedShift`, using the actual target word. -/
lemma admits : (tag s m).admits L (d.action A D) := by
  have vc := (k.clears g (credit z n mint)).kick_mark
    ((z.1.node n).to_mark k.pad k.trim) (fits z n)
  have h := (Spin.clear_eye _).mp vc
  apply (Spin.clear_eye fun i => (M.bench i).F.map (d.action A D i)).mpr
  refine h.congr' ?_
  filter_upwards [z.2] with i e
  obtain ⟨a,b,w,i₁,i₂⟩ := ex i
  rw [e.eq,w,put_cash,(k.full i).damage_iso_seq (pocket_iso _ i₁),
    (k.full i).damage_seq_iso _ (redeem_iso _ i₂)]

lemma carries {P : Plate L} (p : Protected s B x P)
    {r t} (ur : Auth s A r) (ut : Auth s D t) :
    (tag s m).carries L (d.action A D)
      (fun i => P.signedWr i (A i) (r i) _)
      (fun i => P.signedWr i (D i) (t i) _) := by
  have ut' : Auth s (fun i => A i ∪ W i) t := by
    filter_upwards [ut,z.2] with i h e
    exact e.eq.symm ▸ h
  have a := z.1.node n
  have b := union_node z n
  have c := credit z n mint
  have h := Spin.exposedShift p.tight k.full (k.clears g c) (p.covers g c)
    d.val (.of_forall ex)
    (a.to_mark k.pad k.trim) (b.to_mark k.pad k.trim)
    a.spare b.spare (fits z n) ur ut'
  refine ⟨Tendsto.congr' ?_ h.sends, Tendsto.congr' ?_ h.fills⟩
  all_goals
    filter_upwards [z.2] with i e
    rw [e.eq]

omit k z n

lemma dances : Dances L d := by
  intro s B k
  constructor
  · constructor
    · refine .of_forall fun i => ?_
      obtain ⟨a,b,_,h,_⟩ := ex i
      exact ((M.bench i).rank_eq h.iso).symm.trans (Bench.rank_unit _)
    · refine .of_forall fun i => ?_
      obtain ⟨a,b,_,_,h⟩ := ex i
      exact ((M.bench i).rank_eq h.iso).trans (Bench.rank_unit _)
  · intro x m A D z n
    have a := admits k mint ex z n
    refine ⟨a, ?_⟩
    intro _ _ _ _ _ fee ur ut
    exact ⟨a, fun _ _ => carries k mint ex z n (fee ..) ur ut⟩

omit mint ex

public theorem theatre (full : ∀ i, (L i).Full) : Theatre L := by
  intro W
  have localEx (i) : ∃ g K N, ∃ f : Mor K (M.V i (W i) ⊗ₒ N),
      Mint M i (W i) g ∧ Exposes g f := by
    obtain ⟨g,t,-⟩ := turned_bank (full i).supply (M.bench i).S.bank_top (M.V i (W i))
    have m : Mint M i (W i) g := .inl t
    obtain ⟨_,_,_,_,_,_,v,_,e⟩ := t
    exact ⟨_,_,_,_,m,e⟩
  choose g K N f m e using localEx
  exact ⟨⟨K,N,f⟩, dances m e⟩

end Playbill
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
