module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber.Rig.Pile
import OAI.NumberTheory.Langlands.ScoreAlgebra

/-!
# Joint velocity stack outputs
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber

variable {I : Type} {U : UFrame I} {R ι : Type} [CommRing R] [Fintype ι]
  {b : Rig U R ι}
variable {L : Type} [CompleteLattice L] [Ranked L] [CutOK L] {V : Voice b L}

namespace Voice

abbrev ice (V : Voice b L) (s) := V.out (b.stack s 0 (-1))

abbrev fire (V : Voice b L) (s u) := V.out (b.stack s u 1)

variable {s t : Set ι} {u : ι → b.Sensor}

lemma ice_eq (V : Voice b L) (s u) : V.ice s = V.out (b.stack s u (-1)) :=
  congrArg V.out (b.stack_cold ..).symm

namespace Tuned
variable [Finite R] {r : ℝ} (h : V.Tuned r)
include h

lemma pile_zero (s : Set ι) : V.Sworn (b.pile s 0) s.ncard := by
  rw [b.pile_zero]
  exact h.axes s

lemma cold (s : Set ι) : V.Sings (b.stack s 0 (-1)) s.ncard :=
  (h.pile_zero s).cold

lemma hot (o : V.ok (b.stack s u 1)) : V.Sings (b.stack s u 1) s.ncard :=
  ⟨o, h.rates.gauss_stack s u⟩

lemma ice_self (s : Set ι) : (V.ice s).pair (V.ice s) = s.ncard :=
  (h.cold s).hum.pair_self

lemma fire_self (o : V.ok (b.stack s u 1)) :
    (V.fire s u).pair (V.fire s u) = s.ncard :=
  (h.hot o).hum.pair_self

lemma ice_union (d : Disjoint s t) :
    V.ice (s ∪ t) = V.ice s + V.ice t := by
  apply Score2.toScore_injective
  change (V.out ((b.pile _ _).tag _)).toScore = _
  rw [(b.pile_union 0 d).2]
  exact (h.pile_zero s).read_sum (h.pile_zero t) _ _

lemma ice_fire (o : V.ok (b.stack s u 1)) (k : t ⊆ s) :
    - (t.ncard : ℝ) ≤ (V.ice t).pair (V.fire s u) := by
  refine (h.cold t).gain (h.hot o) ?_
  have e := h.rates.pair_stack k u (-1)
  rw [neg_one_mul, b.stack_cold] at e
  exact e.symm

lemma fire_fire (o : V.ok (b.stack s u 1)) (p : V.ok (b.stack t u 1)) (k : t ⊆ s) :
    (t.ncard : ℝ) ≤ (V.fire s u).pair (V.fire t u) :=
  (h.hot o).gain (h.hot p) (by simpa using h.rates.pair_stack k u 1)

lemma ice_apart (d : Disjoint s t) (p : V.ok (b.stack t u 1)) :
    0 ≤ (V.ice s).pair (V.fire t u) :=
  (h.cold s).gain (h.hot p) (Rig.pair_stack_apart d _ _ _ _)

lemma respects_fire (d : Disjoint s t) (p : V.ok (b.stack t u 1)) :
    (h.pile_zero s).key.Respects (V.fire t u) :=
  (h.pile_zero s).respects (h.hot p) (Rig.pair_stack_apart d _ _ _ _)
    (by rw [neg_zero]; exact Rig.pair_stack_apart d _ _ _ _)

lemma sworn_iff :
    V.Sworn (b.pile s u) s.ncard ↔ V.ok (b.stack s u 1) ∧ V.fire s u + V.ice s = 0 := by
  rw [V.ice_eq s u]
  exact ⟨fun o => ⟨o.ok_hot, o.opp'⟩, fun ⟨o,e⟩ =>
    ⟨h.rates.pile s u, o, (show V.ok (b.stack s u (-1)) from
      b.stack_cold s u ▸ (h.cold s).ok), congrArg Score2.toScore e⟩⟩

lemma sworn_empty (u) :
    V.Sworn (b.pile ∅ u) (∅ : Set ι).ncard := by
  rw [h.sworn_iff, fire, ice, b.stack_empty, b.stack_empty, V.out_zero]
  exact ⟨V.ok_zero, Score2.toScore_injective (zero_add (0 : Score L))⟩

lemma sworn_union (d : Disjoint s t)
    (o : V.Sworn (b.pile s u) s.ncard) (p : V.Sworn (b.pile t u) t.ncard) :
    V.Sworn (b.pile (s ∪ t) u) (s ∪ t).ncard := by
  have k := o.sum p (b.apart_pile u u d)
  rw [← Nat.cast_add, ← Set.ncard_union_eq d] at k
  exact k.congr (h.rates.pile _ u) (b.pile_union u d).1 (b.pile_union u d).2

variable [DecidableEq ι]

lemma sworn_singleton {j} (o : V.Row j (u j)) :
    V.Sworn (b.pile {j} u) ({j} : Set ι).ncard := by
  rw [h.sworn_iff, fire, ice, b.stack_singleton, b.stack_axis]
  exact ⟨o.ok, o.opp⟩

lemma pile (o : ∀ j ∈ s, V.Row j (u j)) :
    V.Sworn (b.pile s u) s.ncard := by
  induction s, s.toFinite using Set.Finite.induction_on with
  | empty => exact h.sworn_empty u
  | @insert j s hj _ ih =>
    rw [← Set.singleton_union]
    exact h.sworn_union (Set.disjoint_singleton_left.mpr hj)
      (h.sworn_singleton (o j (.inl rfl))) (ih (fun k hk => o k (.inr hk)))

lemma stack_ok (o : ∀ j ∈ s, V.Row j (u j)) : V.ok (b.stack s u 1) :=
  (h.pile o).ok_hot

lemma fire_union (d : Disjoint s t) (o : ∀ j ∈ s ∪ t, V.Row j (u j)) :
    V.fire (s ∪ t) u = V.fire s u + V.fire t u := by
  have a : V.Sworn (b.pile s u) s.ncard := h.pile fun j hj => o j (.inl hj)
  have c : V.Sworn (b.pile t u) t.ncard := h.pile fun j hj => o j (.inr hj)
  apply Score2.toScore_injective
  change (V.out ((b.pile _ _).tag _)).toScore = _
  rw [(b.pile_union u d).1]
  exact a.read_sum c _ _

end Tuned
end Voice

end OAI.NumberTheory.Langlands.GaloisReciprocity.Chamber
