module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Test

/-!
# Graph hypothesis for rank motion

The two comparison partners have joint erasure property on each of a family of sides.
Each side and partner has vertex observations in the common ranked lattice.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

/-- A cheap noise cuts redundancy in a family of observations down to the ambient
volume. Only the sense of this inequality is needed; the observations need not be
independent over the noise. -/
def LowNoise {L J : Type*} [Lattice L] [BoundedOrder L] [Ranked L]
    (ε : ℝ) (v : J → L) (a : Finset J) : Prop :=
  ∃ n, gap n ⊥ ≤ ε * vol L ∧ ∑ i ∈ a, gap (v i) n ≤ vol L

/-- One comparison partner. Each row vertex `i` connects to the partner vertices `j`,
with shares summing to one. -/
structure Partner (L I J : Type*) where
  obs : J → L
  edge : I → J → L
  share : I → J → ℝ

variable {L I J J' : Type*} [Lattice L] [BoundedOrder L] [Ranked L]

/-- Partner conditions pertaining to the side with vertex set `a`. -/
structure GoodPartner [Fintype J] (ε : ℝ) (v : I → L) (P : Partner L I J)
    (a : Finset I) : Prop where
  noise : LowNoise ε P.obs Finset.univ
  left : ∀ i ∈ a, ∀ j, P.edge i j ≤ v i
  right : ∀ i ∈ a, ∀ j, P.edge i j ≤ P.obs j
  prob : ∀ i ∈ a, ∀ j, P.share i j ∈ Set.Icc 0 ε
  cover : ∀ i ∈ a, ∑ j, P.share i j = 1

variable [Fintype J] [Fintype J']

/-- Graph conditions on one side.

`v` are the observations used in tests (in particular for `Test.eval`).
`full` are enlarged observations incorporating all the edges. -/
structure GoodSide (ε : ℝ) (v full : I → L) (P : Partner L I J) (Q : Partner L I J')
    (a : Finset I) : Prop where
  noise : LowNoise ε full a
  incl : ∀ i ∈ a, v i ≤ full i
  detect : gap ⊤ (a.sup v) ≤ ε * vol L
  main : GoodPartner ε full P a
  spare : GoodPartner ε full Q a
  erasure : ∀ (s : I → Finset J) (t : I → Finset J'),
    (∀ i ∈ a, 1 ≤ (s i).sum (P.share i) + (t i).sum (Q.share i)) →
    gap ⊤ (a.sup fun i => (s i).sup (P.edge i) ⊔ (t i).sup (Q.edge i)) ≤ ε * vol L

/-- Quantitative two-partner graph condition.

Set the parameter `b` at least 1 and at least the number of sides. Only
`v`, observations used in `Test.eval`, and `p`, the main partner's shares used
to compute mean motion, are needed outside the hypothesis. All other graph
data can be existential. -/
def Graph (ε b : ℝ) (v : I → L) (p : I → J → ℝ) : Prop :=
  (0 ≤ ε ∧ ε ≤ 1) ∧ 1 ≤ b ∧
  ∃ (full : I → L) (A : Type) (_ : Fintype A)
    (side : A → Finset I) (P : Partner L I J)
    (J' : Type) (_ : Fintype J') (Q : Partner L I J'),
    Nonempty A ∧ Fintype.card A ≤ b ∧
    (∀ i, ∃ a, i ∈ side a) ∧
    P.share = p ∧
    (∀ i j, p i j = 0 → P.edge i j = ⊥) ∧
    ∀ a, GoodSide ε v full P Q (side a)

theorem vol_nonneg : 0 ≤ vol L := gap_nonneg ..

variable {ε b : ℝ} {v : I → L} {p : I → J → ℝ}

theorem Graph.prob (h : Graph ε b v p) (i : I) (j : J) : p i j ∈ Set.Icc 0 ε := by
  obtain ⟨_, _, full, A, _, side, P, J', _, Q, _, _, cover, rfl, _, h⟩ := h
  obtain ⟨a, hi⟩ := cover i
  exact (h a).main.prob i hi j

theorem Graph.sum (h : Graph ε b v p) (i : I) : ∑ j, p i j = 1 := by
  obtain ⟨_, _, full, A, _, side, P, J', _, Q, _, _, cover, rfl, _, h⟩ := h
  obtain ⟨a, hi⟩ := cover i
  exact (h a).main.cover i hi

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
