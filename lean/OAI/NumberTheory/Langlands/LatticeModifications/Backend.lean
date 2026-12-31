module

public import OAI.MeasureTheory.Langlands.ProductOrZero

public import OAI.NumberTheory.Langlands.LatticeModifications.MaxLike.Detect

/-!
# Gaussian detection backend

Interface for the lower bound. The grade success tests
pick the smooth and oscillation address; we also require the score to
reach threshold. The probability lower bound is relative to the
nominal Gaussian score tail, times the success probability under
exponential tilting.

`Backend.Estimate` is to be proved with `Pair := GaussianPair`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Backend

open MeasureTheory.Langlands
open _root_.MeasureTheory ProbabilityTheory Real Filter
open scoped Topology NNReal

variable {I : Type*}

abbrev Index (g : ℕ) (n : I → ℕ) := Fin g ⊕ (Σ i, Fin (n i))

variable {g : ℕ} {n : I → ℕ}
    (μ : ℝ) (sg b : ∀ i, Fin (n i) → ℝ)
    (z : Fin g → ℝ) (k : ∀ i, Fin (n i + 1))

def success : Set (Index g n → ℝ) :=
  {x | (∀ j, |x (.inl j) - z j| < μ/2) ∧ ∀ i,
    (fun l => sg i l * (x (.inr ⟨i,l⟩) - b i l)) ∈ MaxLike.wins (k i)}

lemma measurableSet_success [Finite I] : MeasurableSet (success μ sg b z k) := by
  rw [success, Set.ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [Set.ofPred_forall]
    refine MeasurableSet.iInter fun j => measurableSet_lt (by fun_prop) measurable_const
  rw [Set.ofPred_forall]
  exact MeasurableSet.iInter fun _ => MaxLike.measurableSet_wins.preimage (by fun_prop)

lemma disjoint_success {z' : Fin g → ℝ} {k' : ∀ i, Fin (n i + 1)}
    (h : (∃ j, μ ≤ |z j - z' j|) ∨ k ≠ k') :
    Disjoint (success μ sg b z k) (success μ sg b z' k') := by
  refine Set.disjoint_left.mpr fun x hx hy => ?_
  rcases h with ⟨j,hj⟩ | h
  · have h₁ := hx.1 j
    have h₂ := hy.1 j
    rw [abs_sub_comm] at h₁
    linarith [abs_sub_le (z j) (x (.inl j)) (z' j)]
  refine h (funext fun i => Fin.ext ?_)
  exact (hx.2 i).unique (hy.2 i)

def alpha (I : Type*) [Fintype I] (g : ℕ) (μ : ℝ) : ℝ :=
  (μ / √(2*π))^g * (2 * μ^2)^(Fintype.card I)

def tail (s Q : ℝ) : ℝ :=
  exp (-s) * exp (-(Q^2)/2) / (Q * √(2*π))

structure Fit (c : Index g n → ℝ) (e : ℝ) : Prop where
  sign (i l) : |sg i l| = 1
  smooth (j) : |c (.inl j) - z j| ≤ e
  osc (i) (l : Fin (n i)) :
    μ - e ≤ (if l.val < (k i).val then 1 else -1) *
      (sg i l * (c (.inr ⟨i,l⟩) - b i l))

/-- The target. -/
def Estimate (Pair : Measure (ℝ × ℝ) → ℝ → ℝ → ℝ → Prop) : Prop :=
  ∀ (I : Type*) [Fintype I] (g : ℕ) (ε : ℝ), 0 < ε →
  ∀ᶠ μ in 𝓝[>] (0:ℝ), ∃ e : ℝ, 0 < e ∧ e < μ ∧
    ∀ s : ℝ, ∀ᶠ Q : ℝ in atTop, ∀ (n : I → ℕ)
      (sg b : ∀ i, Fin (n i) → ℝ)
      (z : Fin g → ℝ) (k : ∀ i, Fin (n i + 1))
      (R : ℝ≥0) (v c : Index g n → ℝ) (law : Index g n → Measure (ℝ × ℝ)),
      (∀ j, Pair (law j) (v j) 1 (c j)) →
      (R : ℝ) + ∑ j, v j = Q^2 →
      ∑ j, v j ≤ e * Q^2 →
      Fit μ sg b z k c e →
      (1-ε) * alpha I g μ * tail s Q ≤
        (prodOrZero (gaussianReal 0 R) (Measure.pi law)).real
          {x | Q^2+s ≤ x.1 + ∑ j, (x.2 j).1 ∧
            (fun j => (x.2 j).2) ∈ success μ sg b z k}

end OAI.NumberTheory.Langlands.LatticeModifications.Backend
