module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Award

/-! # Sampler fee per harvested component -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space Wall

variable {R : Roster} {S : Shape R} {O : Layer S} [NeZero O.level]
         {σ : Type} {Y : Deck O σ} {s : Y.special.gd.Pixel}
         {D : Setting R} {r : Reading D O}
         {d : ℕ} {H : Hasse s d}

variable [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k]
         [Good (pt R.k)] [ChartChow R.k]

/-- Bottom-up budget, using this cutting system to compute I.
Also pays every calibrated cup tax. -/
structure Ledger (H : Hasse s d) (r : Reading D O) where
  proper : H.Proper (S.overhead O.level)
  ribbon : (H.step d).Ribbon
  ticket : ribbon.I → PlaqueRoot D.plaques
  mult : ribbon.I → ℚ
  nonneg i : 0 ≤ mult i
  awarded i z : Y.Wet s z →
    Award r (proper.harvest z) (ribbon.le i) (ticket i) (mult i)
  budget {wt c} : taxes Y r d s H.line wt c →
    c = H.q ^ d * ∑ i, wt (ticket i) * mult i

namespace Ledger

variable (k : Ledger H r)

def integral (wt : PlaqueRoot D.plaques → ℝ) : ℝ :=
  H.q ^ d * ∑ i, wt (k.ticket i) * k.mult i

def tolls : Tolls D.plaques :=
  fun wt c => (∀ p, 0 ≤ wt p) ∧ c = k.integral wt

end Ledger

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
