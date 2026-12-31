module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.LargeBatteryAPI

/-!
# Workspace to absorb sensor words at all scales
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify

open ArithmeticIntersections Arith Filter
open scoped Ac

variable {R : Arith} [R.NeutralTensor]

def stack (C : R.N) : ℕ → R.N
  | 0 => C
  | n+1 => stack C n ⊗ₒ stack C n

theorem stack_mass {C : R.N} (h : (R.ofN C).rank = 1) (n) :
    (R.ofN (stack C n)).rank = 1 := by
  induction n with
  | zero => exact h
  | succ n ih =>
    rw [stack, show (R.ofN (stack C n ⊗ₒ _)).rank =
      (R.ofN (stack C n)).rank * (R.ofN (stack C n)).rank from R.rank_tensor ..,
      ih, mul_one]

structure Press (C W : R.N) where
  one : (R.ofN W).rank = 1
  pad (n : ℕ) : Pad (R.ofN (stack C n)) (R.ofN W)
  small (n : ℕ) : (pad n).rank = 1

open Cardinal

theorem Press.exists_press [LargeBatteryAPI] {Λ : Cardinal.{0}}
    (ec : R.EC Λ) (big : ℵ₀ < Λ.ord.cof) {C : R.N} (hc : (R.ofN C).rank = 1) :
    ∃ W, Nonempty (Press C W) := by
  have := LargeBatteryAPI.cardinal ec
  let m := len R.N
  have mm (X Y) : m (X ⊗ₒ Y) = m X * m Y := R.rank_tensor ..
  have hm (n) : m (stack C n) = 1 := stack_mass hc n
  have := CardinalInterFilter.toCountableInterFilter (batteryFilter (len R.N)) big
  have : (batteryFilter (len R.N)).NeBot := batteryFilter.neBot R.rank_unit mm
  have hf : ∀ᶠ W in batteryFilter (len R.N), ∀ n, FitsIn (stack C n) W :=
    eventually_countable_forall.mpr fun n => batteryFilter.fits (hm n)
  obtain ⟨W, hw, fits⟩ := ((batteryFilter.mass _).and hf).exists
  have pad (n) : ∃ p : Pad (R.ofN (stack C n)) (R.ofN W), p.rank = 1 := by
    obtain ⟨Z, ⟨i⟩⟩ := fits n
    refine ⟨⟨Z, R.nObj.iso ((tBraid _ _).trans i)⟩, ?_⟩
    change m Z = 1
    have h : m (stack C n ⊗ₒ Z) = 1 := (m.iso i).trans hw
    rwa [mm, hm, one_mul] at h
  choose p hp using pad
  exact ⟨W, ⟨⟨hw, p, hp⟩⟩⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify
