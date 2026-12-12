module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Mesh
public import OAI.NumberTheory.Transcendence.Schanuel.Window.Coordinates

/-!
# Sample board

Bundle window partition data, independent of the furnace/burn, field and test
job. Used both for prescribing tests before the prices are sampled,
and for cloud array estimates after.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates

open Filter OAI.NumberTheory.Transcendence.Schanuel Presentation Window

structure Board (ι : Type) where
  P : ℕ
  m : ι → ℕ
  pos : NeZero P
  wide : ∀ i, NeZero (m i)

namespace Board

attribute [instance] Board.pos Board.wide

variable {ι : Type} (w : Board ι)

abbrev N (i : ι) := w.P * w.m i

abbrev all : Reg ι := belt w.P w.m

abbrev win : Reg ι := rack w.m

def mid : Fin w.P := ⟨w.P / 2, Nat.div_lt_self (NeZero.pos _) (by decide)⟩

def Fits (k S R H θ : ℝ) (l : Filter ι) (t : ι → ℝ) : Prop :=
  ∀ᶠ i in l, Mesh k S R H θ (t i) w.P (w.m i)

end Board
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
