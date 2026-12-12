module

public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Sector
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.GrowthBudget

/-!
# Row tensor bookkeeping

*p-adic Schanuel* §8. Putting blocks together. The sector count and width cost
from the scales discussion.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.Test

open OAI.NumberTheory.Transcendence.Schanuel.Presentation Puiseux Real

variable {M : PortLayout} {Y : Finset ℝ}
  {Q C J K : Type} [Fintype Q] [Nonempty Q] [Fintype C] [Nonempty C]
  [Fintype J] [Field K] [NumberField K]

/-- Sector indices: weak compositions on the column labels. -/
def Cells (C : Type) [Fintype C] (l : ℕ) : Set (C →₀ ℕ) :=
  {f | ∑ c, f c = l}

structure Setup (T : Test M Y Q C J K) : Prop where
  assemble (e : J → ℕ+) (s : GrowthBudget K e) :
    (∀ i c, c ∉ Set.range T.pivot → s.Holds (T.block i c)) →
      (s.puff (log (Fintype.card (Q × C)))).Holds (stitch M Y T.block)
  cells (l : ℕ) (i : J → ℤ) (ν : C → ℤ) :
    T.sector l i ν ≠ 0 → ∃ f ∈ Cells C l, ∀ c, ν c = f c
  /-- Sector count for D factors, exact polynomial (fixed lower entry). -/
  count (l D : ℕ) :
    Nat.card (Fin D → Cells C l) =
      Nat.choose (l + (Fintype.card C - 1)) (Fintype.card C - 1) ^ D
  /-- Total square-charge cost / gap, for D factors. -/
  cost (d : Level) (N A : ℝ) (D : ℕ) :
    T.Format d N → 0 < A →
      let β := A * d.lam
      let g := A * (d.R / d.k)
      let hub := Fin D → Q × M.port
      log (Fintype.card hub) = D * log (Fintype.card (Q × M.port)) ∧
        β^2 * log (Fintype.card hub) / g ≤ D * (5 * N) * ((A/d.k) * d.R)

def SetupClaim : Prop :=
  ∀ (M Y) (Q C J K : Type)
    [Fintype Q] [Nonempty Q] [Fintype C] [Nonempty C]
    [Fintype J] [Field K] [NumberField K]
    (T : Test M Y Q C J K), T.Setup

end OAI.NumberTheory.Transcendence.VolumeComparison.Test
