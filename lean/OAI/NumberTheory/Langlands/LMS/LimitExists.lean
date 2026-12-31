module

public import OAI.NumberTheory.Langlands.LimitFixed
import OAI.NumberTheory.Langlands.LMS.VLimit.Spaces.VLimitLaws
import OAI.NumberTheory.Langlands.BT.LimitComplete
import OAI.NumberTheory.Langlands.BT.CAT

/-!
# Existence of LMS limits
-/

namespace OAI.NumberTheory.Langlands.LMS
open Filter

universe v
variable {ι : Type v} {u : Ultrafilter ι}
  {C : ι → Ac.{v}} [∀ i, Tensor (C i)] [∀ i, Rows (C i)]
  {D : Ac.{v}} [Tensor D] [Rows D]
  {t : Bool}

public theorem exists_vlimit (R : Row.Limit u C D) (S : ∀ i, LMS (C i) t)
    (hc : t ∨ ∃ g : ι → ℕ, Tendsto g u atTop) :
    ∃ T, Nonempty (VLimit R S T) := by
  obtain ⟨K⟩ := VLimit.Spaces.nonempty R S
  have hcomplete (A) : CompleteSpace (K.space A) := by
    obtain ⟨a, ha⟩ := R.surj A
    have : CompleteSpace (BT.Full u (fun i => S i (a i))) := by
      rcases hc with h|h
      · subst t; infer_instance
      · exact UltraLimit.completeSpace_of_ci h
    exact (K.row ha).completeSpace
  let T : LMS D := {
    Pt A := K.space A
    complete _ := hcomplete
    cat _ A := by
      have := BTMetric.rankCC (K.space A)
      exact BT.cat (K.space A)
    mass A := by
      obtain ⟨a, ha⟩ := R.surj A
      exact tendsto_nhds_unique (K.row ha).tendsto_mass (by simp)
    rk_zero A := by
      obtain ⟨a, ha⟩ := R.surj A
      exact tendsto_nhds_unique ((K.row ha).tendsto_rk (K.row ha).rep_zero) (by simp)
    act := K.act
    sum := K.sum
    mul := K.mul
    act_refl := K.act_refl
    act_trans := K.act_trans
    act_zero := K.act_zero
    act_sum := K.act_sum
    act_sumAssoc := K.act_sumAssoc
    act_sumComm := K.act_sumComm
    sum_zero_zero := K.sum_zero_zero
    act_mul := K.act_mul
    act_mulAssoc := K.act_mulAssoc
    act_mulComm := K.act_mulComm
    act_oneMul := K.act_oneMul
    act_mulOne := K.act_mulOne
    act_sumMul := K.act_sumMul
    act_mulSum := K.act_mulSum
    mul_zero_zero := K.mul_zero_zero
    rk_act := K.rk_act
    act_shift := K.act_shift
    act_mono := K.act_mono
    rk_sum := K.rk_sum
    sum_shift := K.sum_shift
    sum_sup := K.sum_sup
    rk_mul := K.rk_mul
    shift_mul := K.shift_mul
    mul_sup_left := K.mul_sup_left
    sum_interval := K.sum_interval
    gap_shear := K.gap_shear
  }
  exact ⟨T, ⟨{
    row := K.row
    rep_congr hb _ _ _ hx := K.transfer hb hx
    rep_act_ae := K.rep_act_ae
    rep_sum := K.rep_sum
    rep_mul := K.rep_mul
  }⟩⟩

public theorem vLimitTheory : VLimitTheory.{v} where
  exists_vlimit R S := exists_vlimit R S (.inl rfl)

public theorem limitTheory : LimitTheory.{v} :=
  letI := vLimitTheory.{v}
  VLimitTheory.limitTheory

public theorem exists_limit (u : Ultrafilter ι) (S : ι → LMS D t)
    (hc : t ∨ ∃ g : ι → ℕ, Tendsto g u atTop) :
    ∃ T, Nonempty (Limit u S T) :=
  let ⟨T, ⟨L⟩⟩ := exists_vlimit (Row.Limit.fixed u D) S hc
  ⟨T, ⟨L.toLimit⟩⟩

end OAI.NumberTheory.Langlands.LMS
