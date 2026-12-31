module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.PileOut
import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Voice.Tuned.ModRow
import OAI.NumberTheory.Langlands.Biscore.BiscoreGrid

/-!
# Stack return

Velocity of a sworn stack (each row sworn) determines the row velocities by
subtracting away all other markers. The stack velocity is fixed by small marker
shears. Hence recover row velocities from a near-coincidence of stacks after a
small shear. For period return in the local chamber.

-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι]
  {b : Rig U R ι}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

namespace Voice.Tuned

variable [DecidableEq ι] [Finite R] {r : ℝ} (h : V.Tuned r)
  {s : Set ι} {j : ι} {u u' : ι → b.Sensor}
include h

lemma extract (o : ∀ k ∈ s, V.Row k (u k)) {t} (e : t ⊆ s) :
    V.ice (s \ t) + V.fire s u = V.fire t u := by
  have d : Disjoint (s \ t) t := Set.disjoint_sdiff_left
  have a : V.Sworn (b.pile (s \ t) u) (s \ t).ncard :=
    h.pile (fun k hk => o k hk.1)
  have c : V.Sworn (b.pile t u) t.ncard :=
    h.pile (fun k hk => o k (e hk))
  have f := h.fire_union (u:=u) d
  rw [Set.sdiff_union_of_subset e] at f
  rw [f o, V.ice_eq _ u]
  exact Score2.toScore_injective ((a.comm c (b.apart_pile u u d)).1.neg_pos_add)

lemma recover (o : ∀ k ∈ s, V.Row k (u k)) (hj : j ∈ s) :
    V.ice (s \ {j}) + V.fire s u = V.out (b.row j (u j)) := by
  rw [h.extract o (Set.singleton_subset_iff.mpr hj), fire, b.stack_singleton]

lemma fix_other_fire (o : ∀ k ∈ s, V.Row k (u k)) (v : b.Line j) (hj : j ∉ s) :
    (V.act v.shear).mapScore (V.fire s u) = (V.fire s u).toScore := by
  have eq : ((b.pile s u).move v.shear).tag 1 = (b.pile s u).tag 1 := by
    apply Rig.Pick.hot
    intro i a x y
    rw [Rig.Pick.same_move, b.same_pile, b.same_pile]
    refine forall₂_congr fun k hk => ?_
    simp only [v.other _ _ (ne_of_mem_of_not_mem hk hj)]
  exact ((h.pile o).act v.shear 1).trans (congrArg (fun x => (V.out x).toScore) eq)

variable [Nontrivial R] (v : b.Line j) (e : v.Lifts (Pi.single j 1))
include e

lemma fix_fire (o : ∀ k ∈ s, V.Row k (u k)) :
    (V.act v.shear).mapScore (V.fire s u) = (V.fire s u).toScore := by
  by_cases hj : j ∈ s
  · have d : Disjoint (s \ {j}) {j} := Set.disjoint_sdiff_left
    have f := h.fire_union (u:=u) d
    rw [Set.sdiff_union_of_subset (Set.singleton_subset_iff.mpr hj)] at f
    rw [f o, Score2.toScore_add, RankHom.mapScore_add,
        h.fix_other_fire (s:=s \ {j}) (fun k hk => o k hk.1) v (by simp)]
    congr 1
    rw [fire, b.stack_singleton, ← Rig.Line.hot_single]
    exact (h.shear_single (o j hj) v).trans (h.lift_single (o j hj) v e).symm
  exact h.fix_other_fire o v hj

lemma return_row (o : ∀ k ∈ s, V.Row k (u k)) (o' : ∀ k ∈ s, V.Row k (u' k))
    (p : b.PairLower (b.stack s u 1) (b.move v.shear (b.stack s u' 1)) s.ncard)
    {k} (hk : k ∈ s) :
    V.out (b.row k (u k)) = V.out (b.row k (u' k)) := by
  rw [← h.recover o hk, ← h.recover o' hk]
  refine congrArg (_ + ·) ?_
  apply eq_of_pair_ge (h.fire_self (h.stack_ok o)) (h.fire_self (h.stack_ok o'))
  have y := h.hot (h.stack_ok o')
  rw [← h.fix_fire v e o', fire, y.act]
  exact (h.hot (h.stack_ok o)).gain (y.move v.shear) p

end Voice.Tuned

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
