module

public import OAI.NumberTheory.Langlands.Tensor.Rect
public import OAI.NumberTheory.Langlands.Tensor.Preorder
import OAI.NumberTheory.Langlands.Tensor.Format.Map

/-! 
# Placed tensor dictionary: restrictions

A full array on a nonempty finite list of labels is a tensor in P1.
Here we make explicit that

* even with arbitrary ambient label sets, restriction on sparse
  formats matches usual restriction, testing with one leg at each
  point of a finite list, including after changing presentations
  to a common list;
* monotonicity as used in P1 can equivalently be tested on these.
 -/

noncomputable section
public section

namespace OAI.NumberTheory.Langlands.Tensor

open scoped Classical BigOperators

variable {X K : Type} [Field K]

namespace Test

/-- Restriction criterion at distinct sites. Use in particular with
trivial tariff (`op_trivial_le`) when no norm control is desired. -/
theorem restricts_placed_iff
    {ι : Type} [Finite ι] [Nonempty ι]
    {i : ι → X} (hi : Function.Injective i)
    {α β : ι → Type} [∀ j, Finite (α j)] [∀ j, Finite (β j)]
    {t : (∀ j, α j) → K} {u : (∀ j, β j) → K} {τ : Tariff K} :
    Restricts τ (mk (.legs i) t) (mk (.legs i) u) ↔
      ∃ M : ∀ j, Matrix (β j) (α j) K, (∀ j, τ.op (M j) ≤ 0) ∧ legMap M t = u := by
  obtain ⟨f,hf⟩ := hi.hasLeftInverse
  rw [← restricts_legs_iff]
  constructor
  · intro h
    simpa only [relabel_mk, Format.map_legs, hf.id] using h.relabel f
  · intro h
    simpa only [relabel_mk, Format.map_legs, Function.comp_id] using h.relabel i

/-- Present two tests on a common list, including any required sites. -/
theorem exists_common_list (x y : Test X K) (s : Finset X) :
    ∃ z : Finset X, s ⊆ z ∧
      ∃ (α β : z → Type) (_ : ∀ i, Finite (α i)) (_ : ∀ i, Finite (β i))
        (t : (∀ i, α i) → K) (u : (∀ i, β i) → K),
        x = mk (.legs Subtype.val) t ∧ y = mk (.legs Subtype.val) u := by
  induction x using ind with | _ A t =>
  induction y using ind with | _ B u =>
  let z := s ∪ (A.support ∪ B.support)
  have hA : A.On z := Format.on_iff.mpr fun i hi => by simp [z,hi]
  have hB : B.On z := Format.on_iff.mpr fun i hi => by simp [z,hi]
  exact ⟨z,Finset.subset_union_left, _,_,fun _ => inferInstance,
    fun _ => inferInstance, _,_, hA.encodes_code.mk t, hB.encodes_code.mk u⟩

end Test

/-- Restriction monotonicity of a price amounts to testing tensor
products of linear maps on usual rectangular arrays on each list. -/
theorem Price.mono_iff_legs [Nonempty X] (p : Price X K) :
    (∀ x y, Test.Restricts .trivial x y → p y ≤ p x) ↔
      ∀ (s : Finset X), s.Nonempty →
        ∀ {α β : s → Type} [∀ i, Finite (α i)] [∀ i, Finite (β i)]
          (M : ∀ i, Matrix (β i) (α i) K) (t : (∀ i, α i) → K),
          p.eval (.legs Subtype.val) (legMap M t) ≤ p.eval (.legs Subtype.val) t := by
  constructor
  · intro h s hs α β _ _ M t
    let := hs.to_subtype
    exact h _ _ ((Test.restricts_placed_iff Subtype.val_injective).mpr
      ⟨M, fun _ => Tariff.op_trivial_le _, rfl⟩)
  · intro h x y r
    obtain ⟨w⟩ := ‹Nonempty X›
    obtain ⟨s,hs, α,β,_,_, t,u,rfl,rfl⟩ := x.exists_common_list y {w}
    have hne := (Finset.singleton_nonempty w).mono hs
    let := hne.to_subtype
    obtain ⟨M,-,rfl⟩ := (Test.restricts_placed_iff Subtype.val_injective).mp r
    exact h s hne M t

end OAI.NumberTheory.Langlands.Tensor
