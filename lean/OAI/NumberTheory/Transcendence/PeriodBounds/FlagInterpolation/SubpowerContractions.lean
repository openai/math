module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation.TerminalShears
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Shear
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitIndices

/-!
# Subpower contractions

 For scalar evaluation compare Goad.Snag and FullBand.Shear.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation

open OAI.NumberTheory.Transcendence.Schanuel.MovingFlags Filter Matrix LimitStates
open scoped Alphabet

open FullBand

lemma sub_eval_log {Ω : Type*} {S : OAI.Analysis.Scale Ω} {K : LogScale S.U}
    (tr : S.Trace K) {α : Type*} [SeminormedAddCommGroup α] {z : Ω → α}
    (h : K.log.Sub (seqGerm S.U z)) :
    S.eval (fun ω => Real.log ‖z ω‖) ≤ 0 := by
  open OAI.NumberTheory.Transcendence.Schanuel.Growth in
  rw [OAI.Analysis.Scale.eval, ← show trim S.U (fun _ => (0 : ℝ)) = 0 by simp, OAI.Analysis.trim_le_iff]
  intro ε hε
  filter_upwards [(K.log.sub_seqGerm z).mp h (ε/2) (half_pos hε)] with ω hω
  rw [zero_add]
  apply lt_of_le_of_lt _ (half_lt_self hε)
  rw [tr.weight, inv_mul_le_iff₀ (tr.log_pos ω), mul_comm _ (ε/2)]
  by_cases hz : ‖z ω‖ = 0
  · rw [hz, Real.log_zero]
    exact mul_nonneg (half_pos hε).le (tr.log_pos ω).le
  exact (Real.log_le_iff_le_exp (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))).mpr hω

variable {Ω I : Type} [Digit] [FullBand.Scalars] [StateSpace.ComplexFacts]
  {B : Batch Ω} [B.VanishingBatch] {t : Therm} [Fintype I] [DecidableEq I]
  {K : LogScale B.U} {z : UltraGerm B.U ℂ}

lemma pin_le (tr : B.Trace K) {x : ComplexBand B t I} (hx : x.Maxwell) (nz : z ≠ 0)
    (hz : K.log.Sub z) : pin z x ≤ x := by
  induction z using Germ.inductionOn with
  | _ z =>
    change seqGerm B.U z ≠ 0 at nz
    have n : ∀ᶠ ω in B.U, z ω ≠ 0 := Ultrafilter.eventually_not.mpr fun e => nz (Germ.coe_eq.mpr e)
    change pin (seqGerm B.U z) x ≤ x
    rw [pin_fleck nz x]
    exact hx.wire_scalar_le z n (sub_eval_log tr hz)

variable [StateSpace.ActBlockLaw] [StateSpace.TensorFacts]

lemma jack_constant_le (tr : B.Trace K) {x : ComplexBand B t Unit} (hx : x.Maxwell)
    {g : Matrix I I (UltraGerm B.U ℂ)} (ug : IsUnit g) (hg : K.log.All .sub g) :
    actByGerm g (cfamily fun _ => x) ≤ cfamily fun _ => x :=
  jack_cfamily_le ug fun j i nz => pin_le tr hx nz (hg j i)

lemma jack_constant (tr : B.Trace K) {x : ComplexBand B t Unit} (hx : x.Maxwell)
    {g : Matrix I I (UltraGerm B.U ℂ)} (ug : IsUnit g) (hg : K.log.All .sub g)
    (hi : K.log.All .sub g⁻¹) :
    actByGerm g (cfamily fun _ => x) = cfamily fun _ => x := by
  apply le_antisymm (jack_constant_le tr hx ug hg)
  have ui : IsUnit g⁻¹ := isUnit_iff_exists_inv.mpr ⟨_, matL ug⟩
  have := (actByGerm g).monotone (jack_constant_le tr hx ui hi)
  rwa [jackR ug] at this

end OAI.NumberTheory.Transcendence.PeriodBounds.FlagInterpolation
