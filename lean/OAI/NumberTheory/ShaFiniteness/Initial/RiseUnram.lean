module
import OAI.NumberTheory.RankCircuits.Place.API
import OAI.NumberTheory.ShaFiniteness.Initial.Send
public import OAI.NumberTheory.ShaFiniteness.Initial.Play

/-!
# Only standard primes can ramify
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Init.Play
open Filter OAI.NumberTheory.RankCircuits NSA Growth Square HX

set_option synthInstance.maxSize 4096

variable (u : Play)

theorem escape (q : HPrime) : (∃ p : Nat.Primes, ¬ Unram u.d.K p ∧ q = std p) ∨
    ¬ u.z.k.Ram q := by
  by_cases h : u.z.k.Ram q
  · left
    obtain ⟨p,rfl⟩ := Setup.standard_of_mem (cofinite_unram u.d.K) (x := q)
      (by standardize with h; exact fun k => k h)
    refine ⟨p, fun k => ?_, rfl⟩
    standardize with h; exact k h
  · right; exact h

theorem fade (s : Slot) (q : HPrime) (h : ¬ u.z.k.Ram q) :
    u.z.Sub s q .sep .canon := by
  have e : u.z.sepBill s q = 0 := by
    standardize with h
    rw [Unram.diffLog_eq h]
    simp
  have a := u.z.sub_sep s q
  rwa [e, show ((0 : ℕˢ) : ℤˢ) = 0 by standardize; simp, Mode.twist_zero] at a

end OAI.NumberTheory.ShaFiniteness.Init.Play
