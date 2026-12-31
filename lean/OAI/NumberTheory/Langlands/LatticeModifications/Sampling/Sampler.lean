module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Acoustics
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Taxes
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.FogCut
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Loose
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall Filter _root_.Topology

variable {R : Roster} {S : Shape R} {O : Layer S} {T : Trait S}
         {F : FieldOver R.toGround} {D : Setting R}

/-- Activation within specified precision of the trait tags. -/
def Tuned {r : Reading D O} {M : Model O T} {C : Scene S F}
    (ct : M.deck.Activation r C) (N : Precision S) : Prop :=
  ∃ e, C.At (T.offset N ct.t e)

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k] [NeZero O.level]

variable (M : Model O T) (r : Reading D O) (N : Precision S)
  (d : ℕ) (s : M.deck.special.gd.Pixel) (L : EPicR s.gd)
  (Z : Set (M.deck.space F.ring)) (wt : PlaqueRoot D.plaques → ℝ) (I : ℝ)

structure WallSetup : Prop where
  valid : M.Valid
  loose : M.Loose N
  level : S.Altitude O.level
  dim : d = Nat.card S.Rung
  pos : 0 < d
  union (x) : x ∈ s.set → ∃ G ∈ irreducibleComponents _, x ∈ G ∧ G ⊆ s.set
  cuts : ∃ H : Hasse s d, H.Proper (S.overhead O.level) ∧ H.BasicCut ∧ H.line = L
  rings : Rings r L
  tube : M.deck.Clings Z s
  integral : taxes M.deck r d s L wt I

structure WallSampling : Prop where
  /-- Fixed tags and depths. -/
  fixed {C : Scene S F} (ct : M.deck.Activation r C) :
    Tuned ct N → (acoustic ct s Z L d wt I).Samples
  /-- Uniform also under deep changes to tags and trait element. -/
  scale (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖) (C₀ : Scene S F)
      (ξ : ℝ) (hξ : 0 < ξ) (ε : ℝ) (hε : 0 < ε) :
    ∃ c D H, 0 < c ∧ c < D ∧
      ∀ᶠ j in 𝓝[>] (0 : ℝ), ∀ (C : Scene S F) (ct : M.deck.Activation r C),
        Tuned ct N → ‖ct.t - t‖ ≤ Real.exp (-H) → C₀.TagsNear C H →
          (acoustic ct s Z L d wt I).HasList ξ ε c D j

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
