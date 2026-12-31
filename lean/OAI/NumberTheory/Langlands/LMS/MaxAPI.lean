module

public import OAI.NumberTheory.Langlands.LMS.LMSHeightDefs
public import OAI.NumberTheory.Langlands.LMS.Section

/-!
# The maximal height theorem (statement)

A family of price cap quotes respecting the test budget admits a height.
Paper 7 wave-gaussian G3, with variant needed for Paper 1 realization Q having
a given natural section of slopes.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LMS

universe u v

variable {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v} {G : LMS C}

/-- Tensor-closed price cap proposals; zero on split tests. -/
structure Quotes (G : LMS C) where
  cap {A} : G A → ℝ → Prop
  split {A} {m : G A} (hm : G.Split m) : cap m 0
  mul {A B} {x : G A} {y : G B} {r s} (hx : cap x r) (hy : cap y s) :
    cap (G.mul x y) (r + s)

/-- The budget hypothesis (nonneutral case; `s₀` must then contain all places).
For `p=0` this simplifies to a sum of nonnegative charges,
see `Balanced` and `HaveMax.neutral`. -/
structure Quotes.Budget (q : Quotes G) (n : I → ℝ)
    {L : I → LMS C} (R : ∀ i, G.Solar (L i))
    (p : G.Section) (s₀ : Finset I) : Prop where
  cases : p = 0 ∨ s₀.Nonempty ∧ (∀ i, i ∈ s₀)
  bound {A} {x m : G A} {c} (hx : q.cap x c) (hm : G.Split m)
      (s : Finset I) (hs : s₀ ⊆ s) :
    pairing x (p A) - pairing x (coneAdd (p A) (dilate (∑ i ∈ s, n i) m)) +
      ∑ i ∈ s, n i * (R i).J x (R i m) ≤ c

/-- Neutral budget hypothesis. -/
def Quotes.Balanced (q : Quotes G) (n : I → ℝ)
    {L : I → LMS C} (R : ∀ i, G.Solar (L i)) : Prop :=
  ∀ {A} {x m : G A} {c}, q.cap x c → G.Split m → ∀ s : Finset I,
    ∑ i ∈ s, n i * ((R i).J x (R i m) - pairing x m) ≤ c

structure Quotes.Realized (q : Quotes G) (p : G.Section) {n : I → ℝ}
    {L : I → LMS C} {R : ∀ i, G.Solar (L i)} (H : G.Height n L R) : Prop where
  top_eq (A) : H.top A = rk (p A)
  upper {A} (x : G A) : H.d x ≤ pairing x (p A)
  lower {A} {x : G A} {c} (hx : q.cap x c) : ↑(pairing x (p A) - c) ≤ H.d x

/-- See `haveMax` in MaxClosure. -/
class HaveMax : Prop where
  general {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v}
      {G : LMS C} [G.Cone] [G.Pure] {n : I → ℝ} (hn : ∀ i, 0 < n i)
      {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      {q : Quotes G} {p} {s₀} (hq : q.Budget n R p s₀) :
    ∃ H : G.Height n L R, H.Exact ∧ H.Regular ∧ q.Realized p H
  neutral {C : Ac.{u}} [Tensor C] [Rows C] {I : Type v}
      {G : LMS C} [G.Cone] [G.Pure] {n : I → ℝ} (hn : ∀ i, 0 < n i)
      {L : I → LMS C} {R : ∀ i, G.Solar (L i)}
      {q : Quotes G} (hq : q.Balanced n R) :
    ∃ H : G.Height n L R, H.Exact ∧ H.Regular ∧ H.Neutral ∧
      ∀ {A} {x : G A} {c}, q.cap x c → H.h x ≤ c

end OAI.NumberTheory.Langlands.LMS
