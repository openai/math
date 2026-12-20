module

public import OAI.NumberTheory.ShaAV.Seed.SpanAPI
import OAI.NumberTheory.ShaAV.Metric.Clear
import OAI.NumberTheory.ShaAV.Seed.SecPower

/-!
# Ordinary small sections

Scaled coordinates generate all section spaces and are small for the
canonical metric with archimedean bound uniform even in the field of
definition.
-/

public section

namespace SAV.Span

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC OAI.NumberTheory.ShaFiniteness Real

variable [MetricKit] (X : AV) [X.Standard] [X.Algebraic]

private theorem small_var :
    ∃ (a : ℕ) (C : ℝ), 0 < a ∧ 0 < C ∧
      ∀ (K : Amb), X.Defined K → ∀ i,
        X.SmallSec 1 1 X.act K C ((a : ℂ) • X.var i) := by
  obtain ⟨a, ha, hb⟩ := X.slack.clear
  refine ⟨a, a * X.slack.bound, ha, mul_pos (by exact_mod_cast ha) X.slack.bound_pos,
    fun K hK i => ⟨?_, ?_, ?_⟩⟩
  · rw [X.sec_one]
    exact Submodule.smul_mem _ _ (X.var_mem i)
  · intro g hg x
    change _ * X.coord _ _ = g (_ * _)
    rw [(hK hg).coord_act, map_mul, map_natCast]
  · intro w x
    rw [AV.fee, X.meter_one, pow_one, Pi.smul_apply, smul_eq_mul, map_mul]
    refine le_trans ?_ (b := w.v (a : ℂ) * X.slack w) ?_
    · rw [mul_assoc, mul_comm _ (X.weight w x)]
      exact mul_le_mul_of_nonneg_left (X.weight_coord_le w x i) (w.v.nonneg _)
    · cases w with
      | inf g =>
        rw [World.inf_nat]
        exact (mul_le_mul_of_nonneg_left (X.slack.le_bound _) (by positivity)).trans
          (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))
      | fin e => exact (hb e).trans_eq exp_zero.symm

private theorem span_one :
    ∃ C : ℝ, 0 < C ∧ ∀ (K : Amb), X.Defined K →
      Submodule.span ℂ {f | X.SmallSec 1 1 X.act K C f} = X.sec 1 1 := by
  obtain ⟨a,C,ha,hC,hs⟩ := small_var X
  refine ⟨C,hC,fun K hK => le_antisymm (Submodule.span_le.mpr fun _ hf => hf.mem) ?_⟩
  rw [X.sec_one, X.forms_one]
  refine Submodule.span_le.mpr ?_
  rintro _ ⟨i, rfl⟩
  rw [← inv_smul_smul₀ (by exact_mod_cast ha.ne' : (a : ℂ) ≠ 0) (X.var i)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span (hs K hK i))

theorem plainAPI : PlainAPI := by
  constructor
  intro X _ _
  obtain ⟨C,hC,h⟩ := span_one X
  refine ⟨C,hC,fun K hK d => le_antisymm (Submodule.span_le.mpr fun _ hf => hf.mem) ?_⟩
  simpa only [one_mul, mul_comm C (d : ℝ)] using X.span_small_pow (h K hK).ge d

end SAV.Span
