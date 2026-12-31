module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal.Scenario.Sums

/-! # The exponential fee -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal

open Bose Tensor Filter Topology Matrix Kronecker Classical
open scoped Ac

variable {K : Type} [Field K] {T : Thermal K} {A B D E : Row Wires}

/-- Exponentiate with a divisor. -/
def ef (J : ℝ) (v : EReal) : ENNReal := EReal.exp (v / J)

/-- Read as a real when `v` is below top. -/
def rf (J : ℝ) (v : EReal) : ℝ := (ef J v).toReal

variable {J : ℝ} (hJ : 0 < J)

lemma ef_real (J c : ℝ) : ef J c = ENNReal.ofReal (Real.exp (c/J)) := by
  rw [ef,←EReal.coe_div,EReal.exp_coe]

lemma rf_real (J c : ℝ) : rf J c = Real.exp (c/J) := by
  rw [rf,ef_real,ENNReal.toReal_ofReal (Real.exp_pos _).le]

lemma rf_nonneg (J : ℝ) (v : EReal) : 0 ≤ rf J v := ENNReal.toReal_nonneg

include hJ

lemma ef_add (v w : EReal) : ef J (v+w) = ef J v * ef J w := by
  unfold ef
  rw [EReal.add_div_of_nonneg_right (by simpa using hJ.le),EReal.exp_add]

lemma rf_add (v w : EReal) : rf J (v+w) = rf J v * rf J w := by
  rw [rf,ef_add hJ,ENNReal.toReal_mul]
  rfl

lemma ef_strict : StrictMono (ef J) :=
  fun _ _ h => EReal.exp_strictMono
    (EReal.div_lt_div_right_of_pos (by simpa) (EReal.coe_ne_top _) h)

lemma ef_top : ef J ⊤ = ⊤ := by
  rw [ef,EReal.top_div_of_pos_ne_top (by simpa) (by simp),EReal.exp_top]

lemma ef_bot : ef J ⊥ = 0 := by
  rw [ef,EReal.bot_div_of_pos_ne_top (by simpa) (by simp),EReal.exp_bot]

lemma rf_bot : rf J ⊥ = 0 := by rw [rf,ef_bot hJ,ENNReal.toReal_zero]

lemma ef_lt {v : EReal} : ef J v < ⊤ ↔ v < ⊤ := by
  rw [←ef_top hJ]
  exact (ef_strict hJ).lt_iff_lt

lemma rf_mono {v w : EReal} (hw : w < ⊤) (h : v ≤ w) : rf J v ≤ rf J w :=
  ENNReal.toReal_mono ((ef_lt hJ).mpr hw).ne ((ef_strict hJ).monotone h)

lemma ef_dim (A : Row Wires) :
    ef J ↑(J * Real.log A.dim) = ENNReal.ofReal A.dim := by
  rw [ef_real,mul_div_cancel_left₀ _ hJ.ne',Real.exp_log A.dim_pos]

lemma rf_dim (A : Row Wires) : rf J ↑(J * Real.log A.dim) = A.dim := by
  rw [rf_real,mul_div_cancel_left₀ _ hJ.ne',Real.exp_log A.dim_pos]

lemma rf_rpow_mul (v : EReal) (c : ℝ) :
    rf J v ^ (c*J) = rf 1 (c*v) := by
  rw [rf,ef,ENNReal.toReal_rpow,←EReal.exp_mul,mul_comm c,EReal.coe_mul,
    ←mul_assoc,EReal.div_mul_cancel (by simp) (by simp) (by simpa using hJ.ne'),
    rf,ef,EReal.coe_one,show ∀ z : EReal, z / 1 = z from fun z => by change z * 1⁻¹ = z; simp,mul_comm]

lemma rf_rpow (v : EReal) : rf J v ^ J = rf 1 v := by
  simpa using rf_rpow_mul hJ v 1

namespace Scenario
variable (a : T.Scenario)

lemma Eprice_self (x : T.Raw A) :
    a.Eprice x (aid _) x J = ENNReal.ofReal A.dim ↔ a.V x (aid _) x J = ↑(J * Real.log A.dim) := by
  rw [←ef_dim hJ]
  exact (ef_strict hJ).injective.eq_iff

lemma Eprice_lt {x : T.Raw A} {y : T.Raw B} {f : Mor A.obj B.obj} :
    a.Eprice x f y J < ⊤ ↔ a.V x f y J < ⊤ :=
  ef_lt hJ

lemma Q_id (x y : T.Raw A) :
    rf J (a.V x (aid _) y J) / A.dim = rf J (a.q x y J) := by
  rw [←recover_q,rf_add hJ,rf_dim hJ,mul_div_cancel_right₀ _ A.dim_ne_zero]

end Scenario
end OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Thermal
