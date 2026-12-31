module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT.Appointment

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Wall
open AG Filter Lab Setting Ordnance

variable {R : Roster} {S : Shape R} {A : Ordnance S}
    {σ : Type} [Finite σ]

namespace WT
open Lamp Mint

variable [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k]
    [ReelBase R] [ReelLegend R]
    {a : ℕ} {d : Dial S σ}
    {i : R.I} {j : ℕ} {e : (S.profile i).Aux → ℕ} {x : Input S i a}
    [Subsingleton R.I] [HomeAPI R] [CarryAPI R.toGround] [ReelLegible R]

/-- One can choose to work with plans at arbitrarily high years. -/
theorem Plan.later (u : Plan A d i j e x) (a₀ : A.WTReady) (hd : d.Valid)
    {y : Years S a A.floor} (h : u.year ≤ y) :
    ∃ t : Plan A d i j e x, t.year = y := by
  have v := daily_valid (i := i) a₀ hd y
  have := v.soon
  obtain ⟨c, ⟨k⟩⟩ := ((u.advance a₀ hd h).pass u.cell).exists
  exact ⟨⟨y, c, k.carry v
    (ξ := u.year.2.1.legend i e x) (η := y.2.1.legend i e x)
    (u.reached h) u.recipe⟩, rfl⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.WT
