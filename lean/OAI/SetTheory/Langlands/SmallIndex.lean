module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Order.Filter.CardinalInter

/-!
# Cardinality at most continuum
-/

@[expose] public section

noncomputable section

namespace OAI.SetTheory.Langlands

open Cardinal

/-- An index type of size at most continuum. -/
def SmallIndex (α : Type) : Prop := #α ≤ 𝔠

namespace SmallIndex

variable {α β : Type}

theorem card (h : SmallIndex α) : #α ≤ 𝔠 := h

theorem inj (h : SmallIndex β) (f : α → β) (i : Function.Injective f) : SmallIndex α :=
  (mk_le_of_injective i).trans h

theorem surj (h : SmallIndex α) (f : α → β) (s : Function.Surjective f) : SmallIndex β :=
  (mk_le_of_surjective s).trans h

theorem countable (α : Type) [Countable α] : SmallIndex α :=
  mk_le_aleph0.trans aleph0_lt_continuum.le

theorem real : SmallIndex ℝ := mk_real.le

theorem subtype (h : SmallIndex α) (p : α → Prop) : SmallIndex {x // p x} :=
  h.inj _ Subtype.val_injective

theorem range (h : SmallIndex α) (f : α → β) : SmallIndex (Set.range f) :=
  h.surj (Set.rangeFactorization f) Set.rangeFactorization_surjective

theorem prod (h : SmallIndex α) (k : SmallIndex β) : SmallIndex (α × β) := by
  unfold SmallIndex
  rw [mk_prod, lift_id, lift_id]
  exact (mul_le_mul' h.card k.card).trans (mul_eq_self aleph0_lt_continuum.le).le

theorem sum (h : SmallIndex α) (k : SmallIndex β) : SmallIndex (α ⊕ β) := by
  unfold SmallIndex
  rw [mk_sum, lift_id, lift_id]
  exact (add_le_add h.card k.card).trans (add_eq_self aleph0_lt_continuum.le).le

theorem option (h : SmallIndex α) : SmallIndex (Option α) :=
  (h.sum (countable Unit)).surj (Sum.elim some (fun _ => none))
    (fun | some a => ⟨.inl a,rfl⟩ | none => ⟨.inr (),rfl⟩)

theorem union {s t : Set α} (h : SmallIndex s) (k : SmallIndex t) :
    SmallIndex (↥(s ∪ t)) :=
  (h.sum k).surj (Sum.elim (fun a => ⟨a, Or.inl a.2⟩) (fun a => ⟨a, Or.inr a.2⟩))
    (by rintro ⟨a,h|h⟩; exact ⟨.inl ⟨a,h⟩,rfl⟩; exact ⟨.inr ⟨a,h⟩,rfl⟩)

theorem seq (h : SmallIndex β) : SmallIndex (ℕ → β) := by
  unfold SmallIndex
  rw [← power_def, mk_nat]
  exact (power_le_power_right h.card).trans continuum_power_aleph0.le

open Filter

theorem eventually (h : SmallIndex α) {l : Filter β}
    [CardinalInterFilter l (Order.succ 𝔠)] {p : β → α → Prop}
    (hh : ∀ a, ∀ᶠ b in l, p b a) : ∀ᶠ b in l, ∀ a, p b a :=
  (eventually_cardinal_forall (h.card.trans_lt (Order.lt_succ 𝔠))).mpr hh

end SmallIndex

end OAI.SetTheory.Langlands
