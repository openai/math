module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Sampler
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Ledger

/-!
# Sampling theorem, simultaneous harvest costs

This version computes the cost with the actual cutting system.
It allows arbitrary choice of nonnegative template weights in counting
and computing I, *after* the patrol has been returned. Thus the intended
count may use even an infinite Haar label measure, assigning the template
weights for occurring templates in any integrable count.

The computation of I in any calibrated cup theory (RootRate) also agrees,
so that we will recover the taxes version too.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall Filter _root_.Topology

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
         {F : FieldOver R.toGround} {D : Setting R}

variable {M : Model O T} (r : Reading D O) (N : Precision S)
  {d : ℕ} {s : M.deck.special.gd.Pixel} (H : Hasse s d)
  (Z : Set (M.deck.space F.ring))

variable [NeZero O.level]

structure CutSetup : Prop where
  valid : M.Valid
  loose : M.Loose N
  level : S.Altitude O.level
  dim : d = Nat.card S.Rung
  pos : 0 < d
  union (x) : x ∈ s.set → ∃ G ∈ irreducibleComponents _, x ∈ G ∧ G ⊆ s.set
  cuts : H.Proper (S.overhead O.level)
  vanishing : H.BasicCut
  rings : Rings r H.line
  tube : M.deck.Clings Z s

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]
variable {r H}


def Ledger.HasList {C : Scene S F} (k : Ledger H r)
    (ct : M.deck.Activation r C) (ξ ε c D₀ j : ℝ) : Prop :=
  ∃ L, ∀ wt, (∀ p, 0 ≤ wt p) →
    (acoustic ct s Z H.line d wt (k.integral wt)).Works ξ ε c D₀ j L

structure HarvestSampling (k : Ledger H r) : Prop where
  /-- Fixed tags and depths. -/
  fixed {C : Scene S F} (ct : M.deck.Activation r C)
      (tune : Tuned ct N) (ξ : ℝ) (hξ : 0 < ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c D₀, 0 < c ∧ c < D₀ ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), k.HasList Z ct ξ ε c D₀ j
  /-- Uniform also under deep changes to tags and trait element. -/
  scale (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖) (C₀ : Scene S F)
      (ξ : ℝ) (hξ : 0 < ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c D₀ B, 0 < c ∧ c < D₀ ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), ∀ (C : Scene S F) (ct : M.deck.Activation r C),
        Tuned ct N → ‖ct.t - t‖ ≤ Real.exp (-B) → C₀.TagsNear C B →
          k.HasList Z ct ξ ε c D₀ j

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
