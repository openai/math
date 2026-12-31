module

public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.Mobile
public import OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion.API
public import OAI.NumberTheory.Langlands.ScoreLaw

/-!
# Pairings of finite mobile expressions are observational

When the score bounds at leaves and depth are fixed, closeness for
rank tests implies closeness for expected pairings of any two mobile
expressions. All scalar bounds are in absolute (unnormalized)
rank units except `δ` (the relative tolerance for rank tests),
`B` (an absolute bound on score values) and `ε` (the relative
resulting pairing tolerance).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion

def PairAccuracy (B : ℝ) (n : ℕ) (ε δ : ℝ) : Prop :=
  ∀ {L I G : Type} [Lattice L] [BoundedOrder L] [Ranked L] [Fintype I] [Add G]
    {D : Ac.{0}} [Abel D] [Measured D] [LengthComplete D] {X : D}
    {A : Action L G X} {v : I → L}
    {μ ν : FinLaw (I → G)} {t η : ℝ} {f g},
    A.amp.scale = 1 → Close t v μ ν → t ≤ δ → |η| ≤ δ * len D X →
    Mobile A v η B n f → Mobile A v η B n g →
    |μ.expect (fun s => (f s).pair (g s)) - ν.expect (fun s => (f s).pair (g s))| ≤
      ε * len D X

/-- Pair-mobility principle. -/
def PairMobility : Prop :=
  ∀ {B}, 0 ≤ B → ∀ n, ∀ ε > 0, ∃ δ > 0, PairAccuracy B n ε δ

end OAI.NumberTheory.Langlands.WeightMonodromy.RankMotion
