module

public import OAI.NumberTheory.ExtendedRiemannHypothesis.Price.Defs

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits

open OAI.NumberTheory.Transcendence.Tensor OAI.NumberTheory.ExtendedRiemannHypothesis

/-- Bound on one column of a kernel (`na = true`: entrywise;
`na = false`: column sum; always taking absolute values). -/
def ColumnBound {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool)
    {Y : Type} [Fintype Y] (c : ℝ) (f : Y → K) : Prop :=
  if na then ∀ y, v (f y) ≤ c else ∑ y, v (f y) ≤ c

/-- Generalized price. Scalar charge scaled by `k`. -/
structure QPrice (S : Type) {K : Type} [Field K] (v : AbsoluteValue K ℝ) (na : Bool) (k : ℝ) where
  val {X : Type} [Finite X] (L : Layout S X) (T : X → K) : WithBot ℝ
  val_eq_bot {X : Type} [Finite X] {L : Layout S X} {T : X → K} :
    val L T = ⊥ ↔ T = 0
  val_tmul {X Y : Type} [Finite X] [Finite Y]
      (L : Layout S X) (M : Layout S Y) (T U) :
    val (L.prod M) (tmul T U) = val L T + val M U
  val_smul {X : Type} [Finite X] (L : Layout S X) (c : K) (T) :
    val L (c • T) = scaleBot k (logBot (v c)) + val L T
  mono_kernel {X Y : Type} [Fintype X] [Fintype Y]
      {L : Layout S X} {M : Layout S Y} {T U}
      {f : X × Y → K} (hf : (L.prod M).Pure f)
      (hi : ∀ x, ColumnBound v na 1 (fun y => f (x,y)))
      (h : ∀ y, U y = ∑ x, T x * f (x,y)) :
    val M U ≤ val L T
  binary (s : Finset S) (hs : s.Nonempty) :
    ∃ c : ℝ, ∀ {X : Type} [Finite X] (L : Layout S X), L.supp ⊆ s →
      ∀ T U, val L (T+U) ≤ max (val L T) (val L U) + ↑c

namespace QPrice

variable {S K : Type} [Field K] {v : AbsoluteValue K ℝ} {na : Bool} {k : ℝ}
  (p : QPrice S v na k)

def real {X : Type} [Finite X] (L : Layout S X) (T : X → K) : ℝ :=
  (p.val L T).unbotD 0

/-- Width per nat on a nonempty set. The value on ∅ here is a convention. -/
def width (s : Finset S) : ℝ :=
  p.real (Layout.shared (Subtype.val : s → S) Bool) (shared s Bool K) / Real.log 2

open scoped Classical in
/-- Two-endpoint wire width. Not a metric distance (even self-width
can be positive). -/
def dist (a b : S) := p.width {a,b}

lemma dist_eq [DecidableEq S] (a b : S) : p.dist a b = p.width {a,b} := by
  unfold dist
  congr
  exact Subsingleton.elim ..

end QPrice
end OAI.NumberTheory.RankCircuits
