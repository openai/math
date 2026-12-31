module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Offer
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Altitude
public import OAI.NumberTheory.Langlands.LatticeModifications.Booklet
public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Taxes

/-! # Ordinary sampler service -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

/-- Abstract credential for activation and fees. -/
structure Skill (R : Roster) where
  Empowers {S : Shape R} {O : Layer S} {Y : Deck O Empty}
      {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround} {C : Scene S F} :
    Y.Activation r C → Tariff Y D C → Prop

variable (R : Roster)
variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

/-- Eligibility of the sampler for real positive line prices, in its
finite-team form, simultaneously for all valid calibrations. -/
class Service (skill : Skill R) : Prop where
  fair {S : Shape R} {O : Layer S} [NeZero O.level] {Y : Deck O Empty}
      {D : Setting R} {r : Reading D O}
      {F : FieldOver R.toGround} {C : Scene S F}
      (ct : Y.Activation r C) (vertical : Tariff Y D C)
      (s : Y.special.gd.Pixel) (Z : Set (Y.space F.ring)) (L : EPicR s.gd)
      (emp : skill.Empowers ct vertical)
      (high : S.Altitude O.level)
      (valid : Y.Valid) (sel : Y.Selects s) (close : Y.Clings Z s)
      (tiled : s.gd.Tiled) (pos : L ∈ s.gd.positive) (d : ℕ) (hd : d = Nat.card S.Rung) :
    (shop ct vertical s Z L).Fair (VG F.K) (taxes Y r d s L) d

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
