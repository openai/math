module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.ScaleSplitting

/-!
# Active fee formula

The part of Estimates Lemma 9.2 not requiring activation inputs.
The reach formula includes every edge, by subtraction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

namespace Station

variable {Ω : Type} [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm} (S : Station B t)

def slotCosts (ξ : Splits) : Fin 3 → ℝ :=
  ![S.eta ξ.s, S.eta ξ.a - S.eta ξ.s, 1 - S.eta ξ.a]

/-- Size above bottom and the fractional rule for active size. -/
structure Colored {I : Type} [Finite I] (x : ComplexBand B t I) (r : ℝ) : Prop
    extends S.Inside x where
  reach : S.reachHt x = algebraMap ℝ _ (t.width * r)
  active {b} (h : S.Calm b) :
    S.reachHt (x ⊓ S.bulb I b) = algebraMap ℝ _ (t.width * S.eta b * r)

structure Palette (I : Type) [Fintype I] [DecidableEq I] : Prop where
  line {d e : I → ℤ} (hd : InScale S.N d) (he : InScale S.N e) :
    S.Colored (lineup S.W d e) (∑ i, (d i + (e i : ℝ) + 2 * S.N))
  face (s) {F : Tape _ I} (hf : Fits S.N F) :
    S.Colored (S.face s F) (Fintype.card I * (S.N : ℝ) + ht F)
  slot {x : ComplexBand B t I} {r} (hx : S.Colored x r)
    {ξ} (g : Generic S.K S.N S.W ξ) (j) :
    S.reachHt (x ⊓ S.slot I ξ j) = algebraMap ℝ _ (t.width * S.slotCosts ξ j * r)
  mirror (b) :
    (S.bulb I b).conj = S.bulb I b ∧ (S.veil I b).conj = S.veil I b

structure Rainbow : Prop where
  hot_read (b) : hot S.K S.W b = algebraMap ℝ _ (2 * t.width * S.eta b)
  eta_nonneg (b) : 0 ≤ S.eta b
  eta_le (b) : S.eta b ≤ 1
  eta_anti : Antitone S.eta
  node {p} (hp : Grid.In S.N p) :
    S.Colored (S.W.node p) (p.1 + (p.2 : ℝ) + 2 * S.N)
  palette (I : Type) [Fintype I] [DecidableEq I] : S.Palette I

end Station

class ActiveCostFormula : Prop extends Arena.Facts where
  rainbow [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P σ} (h : S.Pitched P σ) : S.Rainbow

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
