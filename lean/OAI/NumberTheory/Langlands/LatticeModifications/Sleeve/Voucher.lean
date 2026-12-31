module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Schedule
public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Baton

/-!
# Voucher for a motion, renewal pitches
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

variable {I : Type} {M : Machine I} {D : Type}
    {n : ℕ} {Ym : Fin n → I → Tokens} {G : Battery M}

structure Voucher (s : PIT.Station I) (sch : Schedule M D) (w : Qty) (a : D)
    (f : ∀ j, StepOp (Ym j) G) : Prop where
  setup : Schedule.SetUp s ⟨w,fun _ => w,a⟩ Ym G
  authorized : sch.admits ⟨w,fun _ => w,a⟩ f


/-- Stock for renewing one appointment pitch (any requested
number of axes above the cutoff). -/
def Breathes (s : PIT.Station I) (sch : Schedule M D) (w : Qty) (a : D) (d : ℕ) :=
  ∃ b : Baton M, b.Stock s w ∧
    ∀ {N : ℕ}, d < N → ∀ {Y : Fin N → I → Tokens} {E : Battery M}
      {f : ∀ j, StepOp (Y j) E}, b.Paid s w f → Voucher s sch w a f

