module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Billing
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Atrium
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World.Tape
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Audible
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Melody
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.CrossNear

/-! # Registry sales API -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AG Space Wall Filter _root_.Topology

variable (R : Roster)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

class Exchange : Prop where
  fair {S : Shape R} {O : Layer S} [NeZero O.level]
      {σ : Type} [Finite σ] {Y : Deck O σ} {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround}
      {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)}
      {d : ℕ} {H : Hasse s d}
      (K : Registry H r) (P : Y.Spar)
      (a : Atrium H) (rings : Rings r H.line) (still : StillCenter s)
      (h : Y.Clings Z s)
      {C : Scene S F} {ct : Y.Activation r C}
      (cr : Y.Crest ct) (correct : cr.Correct P)
      {X : Type} [MulAction R.JAll X] (W : World C σ X)
      (world : W.Valid) (compat : W.Compatible ct P) (pol : W.WithPolars) :
    (W.outlet cr s Z (price H.line)).Fair (VG F.K) K.tolls d
  scale {S : Shape R} {O : Layer S} [NeZero O.level]
      {Y : Deck O Empty} {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround}
      {s : Y.special.gd.Pixel} {Z : Set (Y.space F.ring)}
      {d : ℕ} {H : Hasse s d}
      (K : Registry H r) (P : Y.Spar)
      (a : Atrium H) (rings : Rings r H.line) (still : StillCenter s)
      (h : Y.Clings Z s)
      (t : unitBall F.K) (ht : 0 < -Real.log ‖t‖) (C₀ : Scene S F)
      (arr : ∀ d p w, ∃! x, Y.Arrived r t d p w x)
      (ξ : ℝ) (px : 0 < ξ) (ε : ℝ) (pe : 0 < ε) :
    ∃ b e N, 0 < b ∧ b < e ∧ ∀ᶠ j in 𝓝[>] 0,
      ∀ (C : Scene S F) (ct : Y.Activation r C) (cr : Y.Crest ct),
        cr.Correct P → (World.plain C).Compatible ct P →
        ‖ct.t - t‖ ≤ Real.exp (-N) → C₀.TagsNear C N →
        ∃ T, ((World.plain C).outlet cr s Z (price H.line)).Market T K.tolls d ξ ε b e j

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
