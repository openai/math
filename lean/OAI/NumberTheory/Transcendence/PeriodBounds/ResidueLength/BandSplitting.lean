module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.CyclicLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.GlobalShift

/-!
# Splitting bands

Instance of cyclic sections. Corollaries for recentering steps
(when supplied the recentering model).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

variable [Digit] {ι : Type} {B L H : DigitBand ι}

namespace DigitBand

variable [Fintype ι] [DecidableEq ι]

def drum (L : DigitBand ι) : CyclicCoordinates (Labels L) where
  Ix := ι
  n i := (L i).len
  roll := .refl _

/-- Unit increments on the wires. -/
def beat (B : DigitBand ι) (i : ι) : Labels B := Pi.single i 1

theorem Parts.rolls (p : B.Parts L H) : L.drum.Rolls B.beat p.split := by
  intro q
  funext j
  change ((DigitRing.chart _ _ (p j).1).symm (q j,0))
        = (∑ i : ι, (q i).val • B.beat i) j
  rw [Finset.sum_apply, Finset.sum_eq_single j]
  · rw [beat, Pi.smul_apply, Pi.single_eq_same, nsmul_eq_mul, mul_one]
    rw [DigitRing.chart_symm_apply, map_zero, add_zero, DigitRing.place, pow_zero, one_mul]
  · intro i _ h
    rw [beat, Pi.smul_apply, Pi.single_eq_of_ne (Ne.symm h), smul_zero]
  · simp

end DigitBand

variable [CyclicCoordinates.Claims] [Finite ι]

theorem DigitBand.Parts.byte (p : B.Parts L H) :
    (carrySet p.split).ncard ≤ 2 ^ Nat.card ι := by
  classical
  cases nonempty_fintype ι
  rw [Nat.card_eq_fintype_card]
  exact (CyclicCoordinates.Claims.formula L.drum p.good _ p.rolls).byte

open scoped Alphabet

theorem DigitBand.Parts.cost (p : B.Parts L H) {T : ℝ} (hT : 0 ≤ T) :
    carryCost p.split T ≤ 2*T*√(Nat.card ι * Real.log 2) :=
  carryCost_le p.byte hT

namespace Glow.Stream

open Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped NNReal

variable [Arena.Facts] {A : Arena} {G : Glow A} (w : G.Stream) (p : B.Parts L H)
    {T : ℝ≥0}

theorem send_bands {l h : ℝ} (ll : 0 ≤ l) (lu : l ≤ T) (hl : 0 ≤ h) (hu : h ≤ T) :
    dist (w.send T (run p.split.symm (A.anchor (Labels L) l ⊠ A.anchor (Labels H) h)))
         (G.bilevel p.split l h)
      ≤ 2*(T:ℝ)*√(Nat.card ι * Real.log 2) :=
  (w.send_step _ ll lu hl hu).trans (p.cost T.2)

theorem send_run_bands {X : Type} [Alphabet X] [AddCommGroup X]
    (e : Labels B ≃+ X) {l h : ℝ} (ll : 0 ≤ l) (lu : l ≤ T) (hl : 0 ≤ h) (hu : h ≤ T) :
    dist (w.send T (run e.toEquiv
            (run p.split.symm (A.anchor (Labels L) l ⊠ A.anchor (Labels H) h))))
         (run e.toEquiv (G.bilevel p.split l h))
      ≤ 2*(T:ℝ)*√(Nat.card ι * Real.log 2) := by
  rw [w.send_run e, dist_run]
  exact w.send_bands p ll lu hl hu

end Glow.Stream

end OAI.NumberTheory.Transcendence.PeriodBounds
