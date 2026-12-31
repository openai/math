module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pencil

/-! # Two-column test -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Scores

open Shadow Filter Topology

variable {G : Ground} {A : Arena G}
variable {k W : Type} [Field k] {P : Pool W}

structure Column (d : Model k P) {ι : Type} [Fintype ι] (x : d.R)
    (g a : ι → d.R) : Prop where
  disjoint : ∃ S T, Disjoint S T ∧ x ∈ d.onWord S ∧ ∀ i, g i ∈ d.onWord T
  eqn : x = ∑ i, a i * g i

/-- Two-column criterion (cf. fc:stack:radical). If the column of
`g`'s is not left-unimodular, then `x` must be zero; a uniform positive
depth version applies when testing at a point. -/
class ColumnTest (d : Model k P) (s : Scores A d.R) : Prop where
  column_zero {ι : Type} [Fintype ι] {x g a} : Column d (ι := ι) x g a →
    (∀ i, s.Clear (g i)) → ¬ LeftCover g → x = 0
  column_depth {ι : Type} [Fintype ι] {x g a} :
    Column d (ι := ι) x g a → ∀ p,
    (∀ i, s.StrictAt (A.inc p) (g i) ∧ s.StrictAt (A.inc p) (a i)) →
    ¬ LeftCover (fun i => s.tan (A.inc p) (g i)) →
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ q in 𝓝 p,
      (∀ i, s.StrictAt (A.inc q) (g i) ∧ s.StrictAt (A.inc q) (a i)) →
      r ≤ s.depth (A.inc q) x

export ColumnTest (column_zero column_depth)
