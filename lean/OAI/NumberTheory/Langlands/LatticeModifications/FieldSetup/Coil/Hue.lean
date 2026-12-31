module

public import OAI.NumberTheory.Langlands.ToriRaw
import OAI.NumberTheory.Langlands.Sounds
import OAI.NumberTheory.Langlands.LatticeModifications.Synch

/-!
# Hue separation on the first digit and convergence to the lid
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands


namespace LatticeModifications.FieldSetup.Coil

open Filter

variable (p : Nat.Primes)

open _root_.WittVector in
private lemma first (q : unitBall (Tilt p.val (Cp p.val))) (hq : ‖q‖ < 1) :
    ‖(Tag.standard p q hq).α.coeff 0‖ = ‖q‖ := by
  rw [Tag.standard_α, ← constantCoeff_apply, map_sub, map_natCast,
    CharP.cast_eq_zero, zero_sub, norm_neg, constantCoeff_apply, teichmuller_coeff_zero]

lemma hue_anti :
    StrictAnti (fun j => ‖(hue p (some j)).α.coeff 0‖) := by
  apply strictAnti_int_of_succ_lt
  intro j
  obtain ⟨q,hq,e⟩ := hue_standard p (some j)
  have hqp : 0 < ‖q‖ := by
    apply norm_pos_iff.mpr
    rintro rfl
    apply hue_distinct p (show some j ≠ none from nofun)
    rw [e]
    simp [Tag.standard_α, hue, pTag]
  let r := (AG.pfrobEquiv _ p.val ^ (1 : ℤ)) q
  have hr : ‖r‖ < ‖q‖ := by
    unfold r
    rw [zpow_one]
    change ‖q ^ p.val‖ < _
    rw [norm_pow]
    exact pow_lt_self_of_lt_one₀ hqp hq p.property.one_lt
  have e' : hue p (some (j+1)) = Tag.F 1 (hue p (some j)) := by
    rw [add_comm, hue, hue, Tag.F_add]
  rw [e', e, Tag.F_standard 1 q hq (hr.trans hq), first, first]
  exact hr

lemma hue_tail (d : ℝ) :
    ∀ᶠ n : ℤ in atTop,
      (hue p (some n)).α - (hue p none).α ∈ Tags.integralDepth p _ d := by
  obtain ⟨s, hs, h⟩ := (beta p).deep
  have hp : (1 : ℝ) < p.val := by exact_mod_cast p.property.one_lt
  obtain ⟨N,hN⟩ := pow_unbounded_of_one_lt (d / s) hp
  filter_upwards [eventually_ge_atTop (N : ℤ)] with n hn
  have hn : d ≤ (p.val : ℝ) ^ n * s :=
    (div_le_iff₀ hs).mp (hN.le.trans (by
      simpa using zpow_le_zpow_right₀ hp.le hn))
  apply Tags.integralDepth_antitone hn
  rw [hue,hue,pTag,Tag.F_α,Tag.residual_α]
  simpa only [map_sub,map_natCast] using (Tags.frob_zpow_mem_integralDepth n).mpr h

end LatticeModifications.FieldSetup.Coil
end OAI.NumberTheory.Langlands
