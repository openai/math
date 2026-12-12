module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.PushPull

/-!
# Checking Maxwell on unit-ball scalars
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth Filter LimitState MovingFlags
open scoped Alphabet

namespace Register

variable {ι α : Type} {M : DigitScale ι} {n : ι → ℕ} [Finite α] [DecidableEq α]
  [StateSpace.Facts] [DigitScale.Facts]
  {x : Register M.toScaledFamily n α}

private lemma arrow_inverse_self (hx : anchor _ _ 0 ≤ x)
    {z w : UltraGerm M.U ℂ} (hz : M.K.log.Sub z) (hw : M.K.log.Sub w)
    (hm : z * w = 1) (h : Arrow (w • (1 : Matrix α α (UltraGerm M.U ℂ))) x x) :
    Arrow (z • (1 : Matrix α α (UltraGerm M.U ℂ))) x x := by
  let := Fintype.ofFinite α
  let g := z • (1 : Matrix α α (UltraGerm M.U ℂ))
  have he : push g (anchor _ _ 0 : Register M.toScaledFamily n α) = anchor _ _ 0 :=
    le_antisymm ((push_le le_rfl).mpr (map_anchor (M.quasi_q ..) _)) (push_lower ..)
  rw [← push_le hx]
  suffices x = push g x from this.ge
  apply eq_of_length_le
  · have t := push_mono (z • (1 : Matrix α α (UltraGerm M.U ℂ))) (h.push_le hx)
    rwa [← push_mul hz.smul_one hw.smul_one, smul_mul_assoc, one_mul, smul_smul, hm, one_smul,
      push_one hx] at t
  · have t := D_push g x (anchor _ _ 0)
    rwa [he, D_of_le (push_lower ..), D_of_le hx, sub_le_sub_iff_right] at t

lemma maxwell_of_unit_ball (hx : anchor _ _ 0 ≤ x)
    (h : ∀ t : ι → ℂ, (∀ᶠ i in M.U, ‖t i‖ ≤ 1) →
      Arrow (seqGerm M.U t • (1 : Matrix α α (UltraGerm M.U ℂ))) x x) :
    Maxwell M x := by
  apply maxwell_iff.mpr
  intro z
  induction z using Germ.inductionOn with
  | _ t =>
    intro hz
    by_cases ht : ∀ᶠ i in M.U, ‖t i‖ ≤ 1
    · exact h t ht
    have ht' := Ultrafilter.eventually_not.mpr ht
    have hu : ∀ᶠ i in M.U, ‖(t i)⁻¹‖ ≤ 1 := by
      filter_upwards [ht'] with i hi
      rw [norm_inv]
      exact inv_le_one_of_one_le₀ (le_of_not_ge hi)
    apply arrow_inverse_self hx hz (M.K.log.sub_of_bounded 1 hu) _ (h _ hu)
    apply Germ.coe_eq (f := fun i => t i * (t i)⁻¹) (g := fun _ => 1) |>.mpr
    filter_upwards [ht'] with i hi
    exact mul_inv_cancel₀ (norm_pos_iff.mp (one_pos.trans (not_le.mp hi)))

end Register

end OAI.NumberTheory.Transcendence.Schanuel
