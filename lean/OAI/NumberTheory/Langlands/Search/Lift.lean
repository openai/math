module

public import OAI.NumberTheory.Langlands.Search.Rank
public import OAI.NumberTheory.Langlands.ScoreLaw
public import Mathlib.Probability.Distributions.Gaussian.Real

/-!
# Gaussian lift hypothesis

Bare input for search. The first lattice has arbitrary total rank (normalize its
pairings by dividing by this total). The lift lattice has total rank one. No price
or height data here.

The lower estimate also needs an extension to tuples of first scores (agreement
on the diagonal); think of reading on separate tensor factors.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open ProbabilityTheory

variable {L S : Type} [CompleteLattice L] [Ranked L] [CompleteLattice S] [Ranked S]

/-- Centered Gaussian lift with the given scale denominator. -/
structure IsGLift (Λ : ℝ) (H : Score L → Score S) : Prop where
  pos : 0 < Λ
  den_pos : 0 < den L
  den_one : den S = 1
  law {F} (hF : Score.L2 F) :
    (H F).law = gaussianReal 0 (F.pair F / (den L * Λ ^ 2)).toNNReal
  pair {F G} (hF : Score.L2 F) (hG : Score.L2 G) :
    (H F).pair (H G) = F.pair G / (den L * Λ ^ 2)

variable {ι : Type} [Fintype ι]

/-- Average pairing across the tuple. -/
def tuplePair (F G : ι → Score L) : ℝ :=
  (∑ i, (F i).pair (G i)) / Fintype.card ι

/-- Lift properties for tuples. -/
structure IsTupleLift (Λ : ℝ) (H : (ι → Score L) → Score S) : Prop where
  pos : 0 < Λ
  den_pos : 0 < den L
  den_one : den S = 1
  law {F : ι → Score L} (hF : ∀ i, (F i).L2) :
    (H F).law = gaussianReal 0 (tuplePair F F / (den L * Λ ^ 2)).toNNReal
  pair {F G : ι → Score L} (hF : ∀ i, (F i).L2) (hG : ∀ i, (G i).L2) :
    (H F).pair (H G) = tuplePair F G / (den L * Λ ^ 2)

/-- Existence of a tuple extension at size `r`. -/
def ExtendsLift (Λ : ℝ) (H : Score L → Score S) (r : ℕ) : Prop :=
  ∃ H' : (Fin r → Score L) → Score S, IsTupleLift Λ H' ∧
    ∀ F : Score L, F.L2 → H' (fun _ => F) = H F

end OAI.NumberTheory.Langlands.Search
