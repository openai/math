module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Peer
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Foundation
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer

/-!
# Ordinary markers on peer walks
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerRead

open Supply Cube Filter
open scoped Ac Topology

variable {I D : Type} {n : ℕ} {M : Machine I} {s : Station I}

private theorem append (adj : s.Adjusted)
    {x y : Qty} {A B : I → Tokens} {m}
    (h : OrdMark s x A m) (sp : RoleSpare s.U A) (f : Fits s A m B)
    (w : s.F.White (x+y))
    (u : Usage s.U s.K s.F (openLane I) B)
    (q : ∀ᶠ i in s.U.f, (B i).Plain) (e : ∀ᶠ i in s.U.f, (B i).width = y) :
    OrdMark s (x+y) (fun i => A i ∪ B i) m := by
  have supY : s.F.supports y := by
    intro c hc
    simpa [h.white.supports c hc] using w.supports c hc
  refine ⟨⟨w,⟨w.supports, ?_, ?_, ?_⟩, h.allowed.union u.toAllowed,
    ?_, h.gate, adj.trim _ (sp.union u.spare.roleSpare)⟩, ?_⟩
  · filter_upwards [h.width.current, f.disj, e] with i hi d eq
    rw [Tokens.width_union d, eq]
    exact hi.add supY
  · filter_upwards [h.width.le, f.disj, e] with i hi d eq
    rw [Tokens.width_union d, eq]
    gcongr
  · intro c ε ε0
    filter_upwards [h.width.upper c ε ε0, f.disj, e] with i hi d eq
    rw [Tokens.width_union d, eq, Pi.add_apply, Pi.add_apply]
    exact le_trans (add_le_add hi le_rfl) (le_of_eq (by abel))
  · filter_upwards [h.marked, f.before] with i hm b
    exact ⟨hm.1.union b, hm.2⟩
  · filter_upwards [h.plain,q] with i a b t ht
    exact (Finset.mem_union.mp ht).elim (a t) (b t)

variable (adj : s.Adjusted)
    {fee : Entry I D} (flat : ∀ i, fee.year i = fee.width)
    {Y : Fin n → I → Tokens} {E : Battery M}
    (a : Schedule.SetUp s fee Y E) (q : Quiet s Y)
    {x : Qty} {A : I → Tokens} {m : I → Marker}
    (h : OrdMark s x A m) (sp : RoleSpare s.U A)
include adj flat a q h sp

lemma stepMark (j) (f : Fits s A m (Y j)) (w : s.F.White (x + fee.width)) :
    OrdMark s (x + fee.width) (fun i => A i ∪ Y j i) m :=
  append adj h sp f w
    (a.usage.mono (.of_forall fun _ _ ht =>
      Finset.mem_biUnion.mpr ⟨j,Finset.mem_univ _,ht⟩))
    (q j)
    ((a.pay j).mono fun _ hi => hi.trans (flat _))

lemma cubeMark (f : Fits s A m (full Y)) (v : Vtx n)
    (w : s.F.White (x + level v • fee.width)) :
    OrdMark s (x + level v • fee.width) (fun i => A i ∪ fill Y v i) m := by
  have sub i : fill Y v i ⊆ full Y i :=
    Finset.biUnion_subset_biUnion_of_subset_left _ (Finset.filter_subset ..)
  refine append adj h sp
    ⟨f.disj.mono fun i d => d.mono_right (sub i),
     f.before.mono fun i b => b.mono (sub i) (by rfl)⟩
    w (a.usage.mono (.of_forall sub)) ?_ ?_
  · filter_upwards [eventually_all.mpr q] with i qi t ht
    obtain ⟨j,_,hj⟩ := Finset.mem_biUnion.mp ht
    exact qi j _ hj
  · filter_upwards [a.disj, eventually_all.mpr a.pay] with i d e
    ext c
    have lvl : level v = (Finset.univ.filter fun j => v j).card := by
      simp [level]
    rw [lvl, fill, Tokens.width, Finset.sum_biUnion]
    swap; exact fun j _ k _ h => d h
    change (∑ j ∈ _, (Y j i).width c) = _
    simp [e,flat]

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.PeerRead
