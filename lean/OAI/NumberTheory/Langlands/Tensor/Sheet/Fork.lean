module

public import OAI.NumberTheory.Langlands.Tensor.Ops

/-! # Binary direct sum -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Tensor.Sheet

variable {X A : Type}

open Classical in
/-- Direct sum on `s`, for nonempty `s` containing both supports (otherwise garbage). -/
def fork (s : Finset X) (x y : Sheet X A) : Sheet X A :=
  if h : s.Nonempty ∧ x.support ⊆ s ∧ y.support ⊆ s then
    direct s h.1 (fun b : Bool => bif b then y else x) (by rintro (_|_); exact h.2.1; exact h.2.2)
  else x

lemma fork_def {s : Finset X} (hs : s.Nonempty) {x y : Sheet X A}
    (hx : x.support ⊆ s) (hy : y.support ⊆ s) :
    fork s x y = direct s hs (fun b : Bool => bif b then y else x)
      (by rintro (_|_); exact hx; exact hy) :=
  dite_eq_left ⟨hs,hx,hy⟩

end OAI.NumberTheory.Langlands.Tensor.Sheet
