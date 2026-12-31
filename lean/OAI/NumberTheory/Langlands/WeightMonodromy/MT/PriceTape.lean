module

public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.PriceBoard

/-!
# Register combinatorics (finite MT boards)

Tapes for disjoint slot sets combine by product.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.MT

open EN Set

namespace Tape

variable {s t u : Set Slot}

def letters (T : Tape s) : T.A ≃ (∀ i : s, i.val.1) :=
  Equiv.ofBijective _ T.bij

/-- Change of tape. -/
def gate (T U : Tape s) : Lab.Gate T.A.lab U.A.lab :=
  ⟨T.letters.trans U.letters.symm, trivial⟩

lemma gate_draw (T U : Tape s) (x : T.A) (i) (hi : i ∈ s) :
    U.draw (T.gate U x) i = T.draw x i :=
  congrFun (U.letters.apply_symm_apply (T.letters x)) ⟨i,hi⟩

lemma gate_apply (T U : Tape s) {α : Type*} {f : Ω → α} (hf : ReadsOnly s f) :
    ∀ x, f (U.draw (T.gate U x)) = f (T.draw x) :=
  fun x => hf.dependsOn (T.gate_draw U x)

/-- Tape with no slots. -/
@[implicit_reducible] def empty (hs : s = ∅) : Tape s where
  A := finiteKit.aunit
  draw := fun _ => 0
  bij := by
    subst s
    exact ⟨fun _ _ _ => rfl, fun _ => ⟨(),funext fun i => i.property.elim⟩⟩

open scoped Classical in
/-- Tape with one slot. -/
@[implicit_reducible] def single (i : Slot) (hs : s = {i}) : Tape s where
  A := i.1
  draw x := Function.update 0 i x
  bij := by
    subst s
    constructor
    · intro x y h
      simpa only [Function.update_self] using congrFun h ⟨i,rfl⟩
    · intro f
      refine ⟨f ⟨i,rfl⟩, ?_⟩
      funext ⟨j,hj⟩
      obtain rfl : j = i := hj
      exact Function.update_self ..

lemma single_draw (i : Slot) (hs : s = {i}) (x : i.1) :
    (single i hs).draw x i = x := by
  unfold single
  classical
  exact Function.update_self ..

open scoped Classical in
/-- Combine two tapes on disjoint slot sets. -/
@[implicit_reducible] def prod (T : Tape s) (U : Tape t) (hu : u = s ∪ t)
    (hd : Disjoint s t) : Tape u where
  A := T.A.prod U.A
  draw x i := if i ∈ s then T.draw x.1 i else U.draw x.2 i
  bij := by
    subst u
    constructor
    · intro x y h
      apply Prod.ext
      · apply T.bij.injective
        funext ⟨i,hi⟩
        simpa only [ite_eq_left hi] using congrFun h ⟨i,Or.inl hi⟩
      · apply U.bij.injective
        funext ⟨i,hi⟩
        simpa only [ite_eq_right (disjoint_right.mp hd hi)] using congrFun h ⟨i,Or.inr hi⟩
    · intro f
      obtain ⟨a,ha⟩ := T.bij.surjective (fun i => f ⟨i.val,Or.inl i.property⟩)
      obtain ⟨b,hb⟩ := U.bij.surjective (fun i => f ⟨i.val,Or.inr i.property⟩)
      refine ⟨(a,b),?_⟩
      funext ⟨i,hi⟩
      rcases hi with hi | hi
      · exact (ite_eq_left hi).trans (congrFun ha ⟨i,hi⟩)
      · exact (ite_eq_right (disjoint_right.mp hd hi)).trans (congrFun hb ⟨i,hi⟩)

section
variable (T : Tape s) (U : Tape t) (hu : u = s ∪ t) (hd : Disjoint s t) (x : T.A × U.A)

lemma prod_draw_left (i) (hi : i ∈ s) :
    (T.prod U hu hd).draw x i = T.draw x.1 i := by
  simp [prod, hi]

lemma prod_draw_right (i) (hi : i ∈ t) :
    (T.prod U hu hd).draw x i = U.draw x.2 i := by
  simp [prod, disjoint_right.mp hd hi]

variable {α : Type*} {f : Ω → α}

lemma prod_apply_left (hf : ReadsOnly s f) :
    f ((T.prod U hu hd).draw x) = f (T.draw x.1) :=
  hf.dependsOn (T.prod_draw_left U hu hd x)

lemma prod_apply_right (hf : ReadsOnly t f) :
    f ((T.prod U hu hd).draw x) = f (U.draw x.2) :=
  hf.dependsOn (T.prod_draw_right U hu hd x)
end

lemma nonempty (hs : s.Finite) : Nonempty (Tape s) := by
  induction s, hs using Set.Finite.induction_on with
  | empty => exact ⟨empty rfl⟩
  | @insert i s hi _ ih =>
    obtain ⟨T⟩ := ih
    exact ⟨(single i rfl).prod T (singleton_union ..).symm (disjoint_singleton_left.mpr hi)⟩

end Tape

def Board.tape (b : Board) : Tape b.slots :=
  Classical.choice (Tape.nonempty b.slots_finite)

end OAI.NumberTheory.Langlands.WeightMonodromy.MT
