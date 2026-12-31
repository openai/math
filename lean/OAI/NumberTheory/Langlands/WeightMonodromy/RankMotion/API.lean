module

public import Mathlib.SetTheory.Cardinal.Finite
public import OAI.NumberTheory.Langlands.FinLaw.Basic
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Graph

/-!
# Rank motion theorem statement

A quantitative version of the
parameter-transport argument used for smoothed prime sums
and for recurrence of weights.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

variable {L I G J D : Type}

/-- Rank tests cannot distinguish the parameter laws to accuracy `η`. -/
def Close [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
    (η : ℝ) (v : I → L) (μ ν : FinLaw (I → G)) : Prop :=
  ∀ (K : Type) [Lattice K] [BoundedOrder K] [Ranked K] (t : Test L I G K),
    |μ.expect (t.eval v) - ν.expect (t.eval v)| ≤ η * t.cost * vol L

/-- Short word in the kick set `S`. -/
def Short [AddCommMonoid G] (M : ℕ) (S : Set G) (g : G) : Prop :=
  ∃ (n : ℕ) (a : Fin n → G), n ≤ M ∧ (∀ l, a l ∈ S) ∧ g = ∑ l, a l

/-- A short word followed by an `R`-step walk with typical sums of observations. -/
def Terminal [AddCommMonoid G] [Fintype J] (M R : ℕ) (S : Set G)
    (p : J → ℝ) (k : J → G) (z : J → D → ℝ) (r : ℝ) (g : G) : Prop :=
  ∃ (g₀ : G) (a : Fin R → J), Short M S g₀ ∧ (∀ l, p (a l) ≠ 0) ∧
    g = g₀ + ∑ l, k (a l) ∧
    ∀ d, |(∑ l, z (a l) d) - R * ∑ j, p j * z j d| ≤ r

/-- Test error. Contributions from tails and retention change, from replacing
the test by a local stat, and from the walk motion on the retention grid. -/
def loss (ε b δ τ : ℝ) (n R : ℕ) : ℝ :=
  (3 * τ + 4 * n * δ) * b + 22 * (b + 3) ^ 2 * ε +
  ((R : ℝ) / n) * (11 * (b + 3) ^ 2 * ε + 8 * δ * b)

/-- A universal starting law, working for all walks of a given length
whose graph hypotheses hold and whose kicks lie in the allowed sets. -/
structure Start [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [AddCommGroup G]
    (δ τ : ℝ) (n M R : ℕ) (S : I → Set G) (v : I → L) (μ : FinLaw (I → G)) : Prop where
  short : ∀ s ∈ μ.support, ∀ i, Short M (S i) (s i)
  walk {ε b : ℝ} {J : Type} [Fintype J] {p : I → J → ℝ} (hg : Graph ε b v p)
      (k : J → G) (hk : ∀ i j, p i j ≠ 0 → k j ∈ S i)
      {D : Type} [Fintype D] (z : I → J → D → ℝ)
      {r : ℝ} (hr : 0 < r)
      (hz : ∀ i, R * ∑ d, ∑ j, p i j * (z i j d) ^ 2 ≤ τ * r ^ 2) :
    ∃ ν : FinLaw (I → G),
      Close (loss ε b δ τ n R) v μ ν ∧
      ∀ s ∈ ν.support, ∀ i, Terminal M R (S i) (p i) k (z i) r (s i)

/-- Rank motion theorem. Parameters:

* `v`: site blocks used by the rank tests
* `S`: allowable kicks at each site in finite abelian group `G`
* `δ`: grid half-cell width and noise quasi-invariance rate
* `τ`: tail probability budget
* `n`: number of retention grid cells
* `M`: short word length cutoff
* `R`: walk length

There exists a common starting law, which is supported on short words but indistinguishable
in rank from laws supported on typical walk outcomes (for **any** one graph at a time). -/
def WalkTheorem : Prop :=
  ∀ {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L]
    [Fintype I] [AddCommGroup G] [Finite G]
    (v : I → L) (S : I → Set G), (∀ i g, g ∈ S i → -g ∈ S i) →
    ∀ (δ τ : ℝ) (n M R : ℕ),
      0 < δ → 0 ≤ τ → τ < 1 / 2 → 0 < n → 2 * n * δ ≤ 1 →
      Nat.card G ≤ τ * (1 + δ) ^ M →
      ∃ μ, Start δ τ n M R S v μ

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
