module

public import OAI.NumberTheory.Langlands.LMS.MaxAPI
import OAI.NumberTheory.Langlands.CAT0Sector

/-! # Closing quotes under sums -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u v
variable {C : Ac} [Tensor C] [Rows C] {G : LMS C}

structure Quotes.Closed (q : Quotes G) : Prop where
  act {A B} (e : Row.Iso A B) {x : G A} {c} (hx : q.cap x c) : q.cap (G.act e x) c
  sum {A B} (h : Row.Same A B) {x : G A} {y : G B} {c d}
      (hx : q.cap x c) (hy : q.cap y d) :
    q.cap (G.sum h x y) ((A.dim * c + B.dim * d) / h.sum.dim)

/-- See ClosedClosure. -/
class HaveClosed : Prop where
  extend {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v}
      {G : LMS C} [G.Cone] [G.Pure] {n : I → ℝ} (hn : ∀ i, 0 < n i)
      {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      {q : Quotes G} {p} {s₀} (hq : q.Budget n R p s₀) :
    ∃ q' : Quotes G, q'.Budget n R p s₀ ∧ q'.Closed ∧
      ∀ ⦃A⦄ ⦃x : G A⦄ ⦃c⦄, q.cap x c → q'.cap x c

theorem Quotes.budget_zero_iff {I : Type*} [G.Cone] {n : I → ℝ} (hn : ∀ i, 0 < n i)
    {L : I → LMS C} {R : ∀ i, G.Solar (L i)} (q : Quotes G) :
    q.Budget n R 0 ∅ ↔ q.Balanced n R := by
  have hw (s : Finset I) : 0 ≤ ∑ i ∈ s, n i := Finset.sum_nonneg fun i _ => (hn i).le
  constructor
  · intro h A x m c hx hm s
    have := h.bound hx hm s (Finset.empty_subset _)
    rw [Section.zero_apply, pairing_zero, coneAdd_comm, coneAdd_zero,
      pairing_comm, pairing_dilate _ _ (hw s), pairing_comm m,
      zero_sub, add_comm, ← sub_eq_add_neg] at this
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] using this
  · intro h
    refine ⟨.inl rfl, ?_⟩
    intro A x m c hx hm s _
    rw [Section.zero_apply, pairing_zero, coneAdd_comm, coneAdd_zero,
      pairing_comm, pairing_dilate _ _ (hw s), pairing_comm m,
      zero_sub, add_comm, ← sub_eq_add_neg]
    simpa only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] using h hx hm s

end OAI.NumberTheory.Langlands.LMS
