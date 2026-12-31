module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Analysis.Normed.Group.Constructions

/-!
# Gap payment on a price stencil

Use `LocalPay K D E cost` where `D` is the cheaper picture and `E` the payer;
`K` is the allowed neighborhood.
Use finite (standard-size) tests; no projected quotient map is claimed.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Crystal

variable {ι σ α β γ : Type*}

/-- Allow prices local to `closedBall z g`, provided the larger closed ball lies in the domain. -/
def CardZone [Fintype ι] (mag : ℝ) (K : Set (ι → ℝ)) (z : ι → ℝ) (g : ℝ) : Prop :=
  0 < g ∧ Metric.closedBall z (mag*g) ⊆ K

abbrev ScoreChart (ι σ α : Type*) :=
  σ → (ι → ℝ) → ℝ → α

variable [Lattice α] [Ranked α] [OrderBot α]
  [Lattice β] [Ranked β] [OrderBot β]

def LocalPay (K : Set (ι → ℝ)) (D : ScoreChart ι σ α) (E : ScoreChart ι σ β)
    (cost : (ι → ℝ) → ℝ) : Prop :=
  ∀ {τ : Type} [Fintype τ] (s : τ → σ) (z : τ → ι → ℝ), (∀ i, z i ∈ K) →
    ∀ (h : τ → ℝ) (a b : Finset τ),
      gap (a.sup fun i => D (s i) (z i) (h i - cost (z i)))
          (b.sup fun i => D (s i) (z i) (h i - cost (z i))) ≤
      gap (a.sup fun i => E (s i) (z i) (h i))
          (b.sup fun i => E (s i) (z i) (h i))

namespace LocalPay

variable {K K' : Set (ι → ℝ)}
  {D : ScoreChart ι σ α} {E : ScoreChart ι σ β} {c d : (ι → ℝ) → ℝ}

lemma refl (K : Set (ι → ℝ)) (D : ScoreChart ι σ α) : LocalPay K D D 0 := by
  intro τ _ s z hz h a b
  simp

lemma restrict (p : LocalPay K D E c) (sub : K' ⊆ K) :
    LocalPay K' D E c :=
  fun s z hz => p s z (fun i => sub (hz i))

lemma trans [Lattice γ] [Ranked γ] [OrderBot γ] {G : ScoreChart ι σ γ}
    (p : LocalPay K D E c) (q : LocalPay K E G d) :
    LocalPay K D G (c + d) := by
  intro τ _ s z hz h a b
  simp_rw [Pi.add_apply, sub_add_eq_sub_sub_swap]
  exact (p s z hz (fun i => h i - d (z i)) a b).trans (q s z hz h a b)

end LocalPay

end OAI.NumberTheory.Langlands.LatticeModifications.Crystal
