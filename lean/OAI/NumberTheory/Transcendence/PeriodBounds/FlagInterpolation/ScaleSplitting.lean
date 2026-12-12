module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.OrientationSeparation

/-!
# Splitting by scale (Estimates Lemma 9.1)

Shrink on the wires by `exp(-r)`, i.e., on FullBand apply `dial r`.
Image and kernel in the interval give complementary axes at
each regular scale, and identify this (complex Maxwell) interval
as the product of the corresponding axis intervals.
We encode the isomorphism by equations: necessarily a lattice
isomorphism since the operations giving the two maps are monotone.

Also the double split (three factors; *p-adic Schanuel*).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

variable {Ω : Type}

/-- Allowed dilution at exponent b. -/
def Knob {u : Ultrafilter Ω} (K : LogScale u) (b : ℝ) (r : Ω → ℝ) : Prop :=
  ∃ T : LogScale u, Pitch K b T ∧ ∃ c : ℝ, 0 < c ∧ r = fun ω => c * T.height ω

namespace Station

variable [Digit] [Arena.Facts] {B : Batch Ω} {t : Therm} (S : Station B t)

/-- Regular exponent. -/
structure Calm (b : ℝ) : Prop where
  pos : 0 < b
  small : b < 1
  avoid : b ∉ reserveDiscontinuities S.K S.N S.W

variable {I : Type} [Finite I]

/-- Length above bottom. Divide by width for signal units. -/
def reachHt (x : ComplexBand B t I) : Ht B.U :=
  x.length - (S.bottom I).length

/-- Two axes give the interval as a product, by meet/join. -/
structure ComplementarySubbands (i j : ComplexBand B t I) : Prop where
  red : S.Inside i
  blue : S.Inside j
  shard : IntervalComplements (S.bottom I) (S.top I) i j
  regen {x} (hx : S.Inside x) : (x ⊓ i) ⊔ (x ⊓ j) = x

variable (I)

/-- The active/dormant splitting at a regular exponent. -/
structure HeightSplit (b : ℝ) : Prop extends S.ComplementarySubbands (S.bulb I b) (S.veil I b) where
  image {r} (hr : Knob S.K b r) : S.projectedFlagBand I r = S.bulb I b
  kernel {r} (hr : Knob S.K b r) : S.hood I r = S.veil I b
  active {r} (hr : Knob S.K b r) {x : ComplexBand B t I} (hx : S.Inside x) :
    S.bottom I ⊔ x.dial r = x ⊓ S.bulb I b
  defect {r} (hr : Knob S.K b r) {x y : ComplexBand B t I} (hx : S.Inside x) (hy : S.Inside y)
    (h : x ≤ y) :
    (y.dial r).D x = S.reachHt (y ⊓ S.bulb I b) - S.reachHt (x ⊓ S.bulb I b)

/-- Three-way splitting. Inverse given by join (here `combine`
also projects its inputs). -/
structure Mosaic (ξ : Splits) : Prop where
  facet (r) : S.Inside (S.slot I ξ r)
  ab : S.slot I ξ 0 ⊔ S.slot I ξ 1 = S.bulb I ξ.a
  bc : S.slot I ξ 1 ⊔ S.slot I ξ 2 = S.veil I ξ.s
  combine_in {x : Fin 3 → ComplexBand B t I} (h : ∀ i, S.Inside (x i)) :
    S.Inside (S.combine ξ x)
  select {x : Fin 3 → ComplexBand B t I} (h : ∀ i, S.Inside (x i)) (r) :
    S.combine ξ x ⊓ S.slot I ξ r = x r ⊓ S.slot I ξ r
  uniform {x : ComplexBand B t I} (h : S.Inside x) : S.combine ξ (fun _ => x) = x
  reach {x : Fin 3 → ComplexBand B t I} (h : ∀ i, S.Inside (x i)) :
    S.reachHt (S.combine ξ x) = ∑ r, S.reachHt (x r ⊓ S.slot I ξ r)

/-- Arbitrary finite number of wires. -/
structure BandClosureLaws : Prop where
  base : S.Inside (S.bottom I)
  summit : S.Inside (S.top I)
  close {x y : ComplexBand B t I} (hx : S.Inside x) (hy : S.Inside y) :
    S.Inside (x ⊓ y) ∧ S.Inside (x ⊔ y)
  rank {x : ComplexBand B t I} (hx : S.Inside x) (r) :
    (x.dial r) ⊓ S.bottom I = (x ⊓ S.hood I r).dial r ∧
    S.reachHt (S.bottom I ⊔ x.dial r) = S.reachHt x - S.reachHt (x ⊓ S.hood I r)
  diluted {r} (hr : 0 ≤ B.eval r) : S.Inside (S.projectedFlagBand I r) ∧ S.Inside (S.hood I r)
  bulb_anti : Antitone (S.bulb I)
  veil_mono : Monotone (S.veil I)
  splinter {b} : S.Calm b → S.HeightSplit I b
  mosaic {ξ} : Generic S.K S.N S.W ξ → S.Mosaic I ξ

structure BandSeparation : Prop where
  bulb_read (b) :
    S.reachHt (S.bulb Unit b) = algebraMap ℝ _ (reserve S.K S.N S.W b * t.width)
  reserve_anti : Antitone (reserve S.K S.N S.W)
  countable : (reserveDiscontinuities S.K S.N S.W).Countable
  carousel (I : Type) [Finite I] : S.BandClosureLaws I

end Station

class BandSplittingLaws : Prop extends Arena.Facts where
  revolves [Digit] {Ω : Type} {B : Batch Ω} [B.VanishingBatch] {t : Therm}
    {S : Station B t} {P σ} (h : S.Ready P σ) : S.BandSeparation

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
