module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial.Gate
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.TiltTensor
import OAI.NumberTheory.Langlands.Score.PairCap
import OAI.NumberTheory.Langlands.Majorant
import OAI.NumberTheory.Langlands.Degree.DegreeReg
import OAI.NumberTheory.Langlands.Degree.HNAlgebra
import OAI.NumberTheory.Langlands.ScoreTensorGrid
import OAI.NumberTheory.Langlands.Degree.HNMean

/-!
# Irrationality transfer by pairing under tilt
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial

open ArithmeticIntersections Arith
open scoped Ac

open Filter _root_.Topology

variable {R : Arith} [Ambient R] (C S : R.Bundle)
variable (X : (C.tensor S).Cut) (h : ℝ)
variable (neut : C.Neutral) (pos : 0 < h)
variable (cap : ∀ a, rk (X ⊓ (tLeft C.gen).sub a) ≤ h * rk a)

include neut pos cap

local notation "P" => Sb.pair C.gen S.gen

private lemma capped {E H} (k : C.Perturbation S C.degree E H) (t M : ℝ)
    (bound : ∀ v, E v ≤ ((M + t * rk v : ℝ) : EReal)) :
    H X ≤ ((h * M + t * rk X : ℝ) : EReal) := by
  have z : C.degree.hn = 0 := C.degree.hn_eq_zero_iff.mpr
    ⟨neut.nonpos, show C.d ⊤ = 0 from by rw [Bundle.d_top, neut.deg, EReal.coe_zero]⟩
  have mix : H.hn = (P).tensor C.degree.hn E.hn := by
    obtain ⟨_,_,_,l,f,g,e,rfl,rfl⟩ := k
    rw [e]
    exact C.hn_tilt_tensor S l f g
  apply (H.le_pair_hn X).trans
  rw [mix, z, IndepPair.zero_tensor, EReal.coe_le_coe_iff, ← sub_le_iff_le_add]
  apply (Score.pair_ind_le_call (P).rightHom E.hn_l1 cap t).trans
  rw [← E.profit_eq_callPayoff]
  refine mul_le_mul_of_nonneg_left (E.profit_le fun v => ?_) pos.le
  rw [Degree.net, EReal.sub_le_iff_le_add (by simp) (by simp), ← EReal.coe_add]
  exact bound _

private lemma tilted (U : S.Cut) (le : X ≤ (tLeft C.gen).sub U) (rx : rk X = h * rk U)
    (t : ℝ) (ht : 0 ≤ t) :
    (C.tensor S).d X ≤ ((h * S.degree.reg t U : ℝ) : EReal) := by
  let n : NNReal := ⟨2*t, by positivity⟩
  have k : C.Perturbation S C.degree S.degree (C.tensor S).degree :=
    ⟨_, _, _, .nil, by simp, by simp, by simp, by simp, (Bundle.tilt_nil _).symm⟩
  have k : C.Perturbation S C.degree (S.degree + n • Degree.cut U)
      ((C.tensor S).degree + n • Degree.cut ((tLeft C.gen).sub U)) :=
    (C.stable_perturbation S).swap.left_cut k U n
  have bd := capped C S X h neut pos cap k t (S.degree.reg t U + t * rk U) (fun v => by
    rw [Degree.add_apply, Degree.smul_apply, Degree.cut_apply, ← EReal.coe_mul]
    apply (add_le_add_left (S.degree.le_reg_add ht U v) _).trans
    rw [← EReal.coe_add, EReal.coe_le_coe_iff, rdist, gap, gap, inf_comm U]
    rw [show (n : ℝ) = 2 * t from rfl]
    exact le_of_eq (by ring))
  rw [Degree.add_apply, Degree.smul_apply, Degree.cut_apply, inf_eq_left.mpr le,
    ← EReal.coe_mul, ← EReal.le_sub_iff_add_le (.inl (EReal.coe_ne_bot _))
      (.inl (EReal.coe_ne_top _)), ← EReal.coe_sub] at bd
  apply bd.trans
  rw [EReal.coe_le_coe_iff, rx]
  rw [show (n : ℝ) = 2 * t from rfl]
  exact le_of_eq (by ring)

omit neut pos cap in
theorem gateProof : Gate := by
  intro R _ C S X h U neut pos cap le rx eq
  have bd : (C.tensor S).d X ≤ (h : EReal) * S.d U := by
    refine ge_of_tendsto (EReal.Tendsto.const_mul (S.degree.tendsto_reg U)
      (.inl (EReal.coe_ne_bot _)) (.inl (EReal.coe_ne_top _))) ?_
    filter_upwards [eventually_ge_atTop 0] with t ht
    rw [← EReal.coe_mul]
    exact tilted C S X h neut pos cap U le rx t ht
  rw [eq, EReal.mul_bot_of_pos (EReal.coe_pos.mpr pos)] at bd
  exact le_bot_iff.mp bd

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Dial
