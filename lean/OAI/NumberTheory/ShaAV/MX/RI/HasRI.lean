module
public import Mathlib.Data.Matrix.Basic

/-!
# A predicate for surjectivity with controlled right inverse
-/

@[expose] public section

namespace SAV.MX

variable {R α β : Type*} [Semiring R] [DecidableEq α] [Fintype β]

/-- There is a right inverse to `A` whose entries satisfy `P`. -/
def HasRI (P : R → Prop) (A : Matrix α β R) : Prop :=
  ∃ D : Matrix β α R, A * D = 1 ∧ ∀ i j, P (D i j)

namespace HasRI

variable {P Q : R → Prop} {A : Matrix α β R}

lemma mono (h : HasRI P A) (hPQ : ∀ x, P x → Q x) : HasRI Q A := by
  obtain ⟨D,hD,hP⟩ := h
  exact ⟨D, hD, fun i j ↦ hPQ _ (hP i j)⟩

lemma of_columns (h : ∀ j : α, ∃ c : β → R, (∀ k, P (c k)) ∧
    ∀ i, ∑ k, A i k * c k = if i = j then 1 else 0) : HasRI P A := by
  choose c hc h using h
  refine ⟨Matrix.of (fun k j ↦ c j k), ?_, fun k j ↦ hc j k⟩
  ext i j
  rw [Matrix.mul_apply, Matrix.one_apply]
  exact h j i

end HasRI

end SAV.MX
