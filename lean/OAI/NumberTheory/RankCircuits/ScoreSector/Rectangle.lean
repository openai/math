module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Basic

/-! ## Layout subrectangles -/

@[expose] public section
noncomputable section
open scoped Classical
open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis
variable {S I K X Y : Type} {L : Layout S X}

namespace OAI.NumberTheory.Transcendence.Tensor.Layout

/-- A set closed under pasting when nonempty. -/
def Rectangle (L : Layout S X) (s : Set X) : Prop :=
  s.Nonempty → ∀ x, (∀ a, ∃ y ∈ s, L.rel a x y) → x ∈ s

namespace Rectangle
variable {s : Set X}

/-- Inherited layout. -/
def layout (h : L.Rectangle s) : Layout S s where
  rel a x y := L.rel a x y
  equivalence _ := ⟨fun _ => L.refl _ _, fun h => L.symm h, fun h g => L.trans h g⟩
  separate g := Subtype.ext (L.separate g)
  glue x f := by
    obtain ⟨y, hy⟩ := L.glue x (fun a => f a)
    exact ⟨⟨y, h ⟨x, x.property⟩ y (fun a => ⟨f a, (f a).property, hy a⟩)⟩, hy⟩

lemma local_val (h : L.Rectangle s) : h.layout.Local L Subtype.val := fun _ _ _ => id

lemma supp_subset (h : L.Rectangle s) : h.layout.supp ⊆ L.supp :=
  fun _ ⟨x,y,hxy⟩ => ⟨x,y,hxy⟩

end Rectangle
end OAI.NumberTheory.Transcendence.Tensor.Layout

namespace OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
variable [Field K] {v : AbsoluteValue K ℝ} [Finite X] (P : FlexPrice S v) {s : Set X}

lemma val_rectangle (h : L.Rectangle s) (T : X → K) :
    P.val h.layout (fun x => T x) = P.val L (s.indicator T) := by
  apply le_antisymm
  · exact P.val_le_of_pull h.local_val fun x => (Set.indicator_of_mem x.property _).symm
  · let := Fintype.ofFinite s
    refine P.val_le_of_push h.local_val fun x => ?_
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, Finset.sum_eq_single (⟨x,hx⟩ : s)]
      · simp
      · exact fun _ _ ne => ite_eq_right fun e => ne (Subtype.ext e)
      · simp
    · rw [Set.indicator_of_notMem hx]
      symm
      apply Finset.sum_eq_zero
      intro y _
      exact ite_eq_right fun (e : ↑y = x) => hx (e ▸ y.property)

lemma real_rectangle (h : L.Rectangle s) (T : X → K) :
    P.real h.layout (fun x => T x) = P.real L (s.indicator T) := by
  rw [real, val_rectangle]; rfl

end OAI.NumberTheory.ExtendedRiemannHypothesis.FlexPrice
