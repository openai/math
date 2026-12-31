module

public import OAI.NumberTheory.Langlands.LatticeModifications.LongBridge.Scope
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
import OAI.NumberTheory.Langlands.LatticeModifications.WorthBasic

/-! Scope clock with aperture yaw. -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Clerk

open Filter
open scoped _root_.Topology

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Set (Offset S.n F)}

def clock (e : Eagle s Ω) : LongBridge.Clock where
  t := e.depth
  q j n := Worth.yaw n * j

variable {e : Eagle s Ω}

lemma clock_valid (h : e.Valid) : (clock e).Valid where
  late := h.air.depth_tendsto
  close {j} _ := by
    simpa only [one_mul, clock, Rat.cast_mul] using Worth.yaw_tendsto.mul_const (j : ℝ)
  room {j} hj := by
    refine (h.air.margin_tendsto.atTop_mul_const (Rat.cast_pos.mpr hj)).congr ?_
    intro n
    simp only [clock,Rat.cast_mul]
    ring

lemma ask_eq (j : ℚ) (n : ℕ) (x : ℝ) :
    (clock e).ask j n x = ↑(Worth.yaw n) * (j : ℝ) + x / e.depth n :=
  congrArg (· + _) (Rat.cast_mul ..)

end OAI.NumberTheory.Langlands.LatticeModifications.Clerk
