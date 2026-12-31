module

public import OAI.NumberTheory.Langlands.TiltOfCp
public import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.NumberTheory.Padics.ProperSpace

/-!
# Cyclotomic powers in the tilt

The kernel of the sharp map is additively parametrized by the p-adic
integers; normalize using our chosen `eps`. See also `Kummer`.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.Tilt

open ArithmeticGeometry.Langlands

open Topology Filter

variable (p : ℕ) [Fact p.Prime]

public lemma val_eps_primitive (n : ℕ) :
    IsPrimitiveRoot ((eps p).val.val n) (p ^ n) :=
  (Sen.zeta_primitive p n).map_of_injective (algebraMap (QpBar p) (Cp p)).injective

private def z (n : ℕ) (u : ℤ_[p]) : Cp p :=
  (eps p).val.val n ^ (u.toZModPow n).val

private lemma continuous_z (n : ℕ) : Continuous (z p n) := by
  refine continuous_iff_continuousAt.mpr fun u => ?_
  have hp : 0 < (p : ℝ) := Nat.cast_pos.mpr (Nat.Prime.pos Fact.out)
  refine ContinuousAt.congr (f := fun _ => z p n u) continuousAt_const ?_
  filter_upwards [Metric.ball_mem_nhds u (zpow_pos hp (-(n : ℤ)))] with v hv
  have : u.toZModPow n = v.toZModPow n := by
    rw [eq_comm, ← sub_eq_zero, ← map_sub, ← RingHom.mem_ker,
      PadicInt.ker_toZModPow, ← PadicInt.norm_le_pow_iff_mem_span_pow, ← dist_eq_norm]
    exact (Metric.mem_ball.mp hv).le
  simp only [z, this]

private lemma z_natCast (n k : ℕ) : z p n k = (eps p).val.val n ^ k := by
  rw [z, map_natCast, ZMod.val_natCast, (val_eps_primitive p n).eq_orderOf, pow_mod_orderOf]

private lemma z_pow (u : ℤ_[p]) (n : ℕ) : z p (n+1) u ^ p = z p n u := by
  refine PadicInt.denseRange_natCast.induction_on u
    (isClosed_eq ((continuous_z p _).pow _) (continuous_z p _)) fun k => ?_
  rw [z_natCast, z_natCast, pow_right_comm, val_pow_p]

/-- p-adic powers of ε; bijective onto the sharp kernel. -/
public def epsPow (u : ℤ_[p]) : Tilt p (Cp p) :=
  ⟨fun n => z p n u, z_pow p u⟩

public section

variable {p}

lemma val_epsPow (u : ℤ_[p]) (n : ℕ) :
    (epsPow p u).val n = (eps p).val.val n ^ (u.toZModPow n).val := by rfl

@[simp] lemma sharp_epsPow (u : ℤ_[p]) : (epsPow p u).sharp = 1 :=
  show (eps p).val.sharp ^ _ = _ from by rw [sharp_eps, one_pow]

@[simp] lemma norm_epsPow (u : ℤ_[p]) : ‖epsPow p u‖ = 1 := by
  rw [← norm_sharp, sharp_epsPow, norm_one]

lemma epsPow_ne_zero (u : ℤ_[p]) : epsPow p u ≠ 0 := by
  rw [← norm_pos_iff, norm_epsPow]
  exact zero_lt_one

variable (p)

@[simp] lemma epsPow_natCast (k : ℕ) : epsPow p k = (eps p).val ^ k := by
  ext n
  rw [val_pow]
  exact z_natCast p n k

@[simp] lemma epsPow_zero : epsPow p 0 = 1 := by simpa using epsPow_natCast p 0
@[simp] lemma epsPow_one : epsPow p 1 = (eps p).val := by simpa using epsPow_natCast p 1

@[fun_prop] lemma continuous_epsPow : Continuous (epsPow p) := by
  apply isEmbedding_val.isInducing.continuous_iff.mpr
  exact continuous_pi (continuous_z p)

lemma injective_epsPow : Function.Injective (epsPow p) := by
  intro u v e
  refine PadicInt.ext_of_toZModPow.mp fun n => ZMod.val_injective _ ?_
  apply (val_eps_primitive p n).pow_inj (ZMod.val_lt _) (ZMod.val_lt _)
  rw [← val_epsPow, ← val_epsPow, e]

lemma isEmbedding_epsPow : IsEmbedding (epsPow p) :=
  ((continuous_epsPow p).isClosedEmbedding (injective_epsPow p)).isEmbedding

variable {p}

lemma epsPow_add (u v : ℤ_[p]) : epsPow p (u + v) = epsPow p u * epsPow p v := by
  refine PadicInt.denseRange_natCast.induction_on₂ ?_ ?_ u v
  · exact isClosed_eq (by fun_prop) (by fun_prop)
  · intros
    rw [← Nat.cast_add, epsPow_natCast, epsPow_natCast, epsPow_natCast, pow_add]

lemma epsPow_neg (u : ℤ_[p]) : epsPow p (-u) = (epsPow p u)⁻¹ :=
  eq_inv_of_mul_eq_one_left (by rw [← epsPow_add, neg_add_cancel, epsPow_zero])

lemma epsPow_sub (u v : ℤ_[p]) : epsPow p (u - v) = epsPow p u / epsPow p v := by
  rw [sub_eq_add_neg, epsPow_add, epsPow_neg, div_eq_mul_inv]

lemma epsPow_mul_natCast (u : ℤ_[p]) (n : ℕ) : epsPow p (u * n) = epsPow p u ^ n := by
  induction n with
  | zero => simp
  | succ _ ih => rw [Nat.cast_succ, mul_add, mul_one, epsPow_add, ih, pow_succ]

lemma existsUnique_epsPow {x : Tilt p (Cp p)} (hx : x.sharp = 1) : ∃! u, epsPow p u = x := by
  let K (n : ℕ) := {u | (epsPow p u).val n = x.val n}
  have closed (n) : IsClosed (K n) :=
    isClosed_eq ((continuous_val n).comp (continuous_epsPow p)) continuous_const
  have : (⋂ n, K n).Nonempty := by
    refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed K ?_ ?_
      (closed 0).isCompact closed
    · intro n u hu
      change (epsPow p u).val _ = _ at hu ⊢
      rw [← val_pow_p, hu, val_pow_p]
    · intro n
      have hx' : x.val n ^ (p ^ n) = 1 :=
        (show _ = x.val 0 by simpa only [zero_add] using val_pow_p_pow x n 0).trans hx
      obtain ⟨i, _, hi⟩ := (val_eps_primitive p n).eq_pow_of_pow_eq_one hx'
      refine ⟨i, ?_⟩
      change (epsPow p i).val _ = _
      rw [epsPow_natCast, val_pow, hi]
  obtain ⟨u, hu⟩ := this
  have e : epsPow p u = x := ext (Set.mem_iInter.mp hu)
  exact ⟨u, e, fun _ hv => injective_epsPow p (hv.trans e.symm)⟩

end
end OAI.NumberTheory.Langlands.Tilt
