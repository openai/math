module

public import OAI.NumberTheory.Transcendence.Groups.RSys.Defs

/-!
# Adjoining generators to a tensor category
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys.Pred

variable {K : IntermediateField ℚ ℂ} {I : Type*} (p : Pred K I)
variable {α : Type*} {m : α → Type} [∀ i, DecidableEq (m i)] [∀ i, Fintype (m i)]

/-- The predicate consisting of the given family of systems. -/
inductive Members (B : ∀ i, RSys K I (m i)) : Pred K I where
  | of (i : α) : Members B (B i)

/-- Adjoin generators and close under tensor constructions. -/
abbrev Adjoin (B : ∀ i, RSys K I (m i)) : Pred K I :=
  Generate (p ⊔ Members B)

variable {p} {B : ∀ i, RSys K I (m i)}
variable {n : Type} [DecidableEq n] [Fintype n] {X : RSys K I n}

lemma members_le_iff : Members B ≤ p ↔ ∀ i, p (B i) :=
  ⟨fun h i => h _ _ _ _ (.of i), by rintro h _ _ _ _ ⟨i⟩; exact h i⟩

lemma adjoin_of (hx : p X) : p.Adjoin B X :=
  .of (.inl hx)

lemma le_adjoin (p : Pred K I) (B : ∀ i, RSys K I (m i)) : p ≤ p.Adjoin B :=
  fun _ _ _ _ => adjoin_of

lemma adjoin_mem (p : Pred K I) (B : ∀ i, RSys K I (m i)) (i : α) : p.Adjoin B (B i) :=
  .of (.inr (.of i))

lemma adjoin_le {q : Pred K I} (hq : q.TensorClosed) (h : p ≤ q) (hB : ∀ i, q (B i)) :
    p.Adjoin B ≤ q :=
  generate_le (sup_le h (members_le_iff.mpr hB)) hq

lemma tensorClosed_adjoin (p : Pred K I) (B : ∀ i, RSys K I (m i)) :
    (p.Adjoin B).TensorClosed :=
  tensorClosed_generate _

end OAI.NumberTheory.Transcendence.Groups.RSys.Pred
