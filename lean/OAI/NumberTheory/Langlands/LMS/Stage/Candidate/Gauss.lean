module

public import OAI.NumberTheory.Langlands.LMS.Stage.Candidate.Ultra
public import OAI.NumberTheory.Langlands.LMS.Stage.Ruler.Replicate
public import OAI.NumberTheory.Langlands.LMS.Convolution
public import OAI.NumberTheory.Langlands.LMS.DyadicMix
import OAI.NumberTheory.Langlands.Gaussian.Iid
import OAI.NumberTheory.Langlands.BT.Limit.Rep.LimitGaussZero
import OAI.NumberTheory.Langlands.LMS.Stage.ExtensionJump
import OAI.NumberTheory.Langlands.LMS.Centered

/-!
# Gaussian jump via replicated powers
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage.Candidate

open Geometry.Langlands MeasureTheory.Langlands Probability.Langlands
open EN _root_.MeasureTheory ProbabilityTheory Filter

variable {V : Type} {n : V → ℝ} {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n}

private lemma ltwo {A} {x : S.G A} (hx : S.G.Centered x) :
    IsCenteredL2 (displacement 0 x) where
  prob := by rw [isProbabilityMeasure_iff_real, displacement_univ, S.G.mass]
  integrable_sq := (memLp_displacement ..).integrable_sq
  mean := by rw [integral_displacement, hx.rk_eq, S.G.rk_zero, sub_zero]

variable [Rack.LimitAPI] [HaveRuler.{0,0}]

private theorem replicate_n (conv : ConvolutionAPI.{0}) (S : Stage C n) (m : ℕ) :
    ∃ k : Candidate S, ∀ {A} {x : S.G A}, S.G.Centered x → ∀ t,
      charFun (displacement 0 (k.j.map .gen x)) t =
        charFun (dyadicConv (displacement 0 x) m) ((√(2 ^ m))⁻¹ * t) := by
  induction m with
  | zero =>
    refine ⟨⟨C, S, .refl S, Jump.admissible_refl S⟩, ?_⟩
    intro A x hx t
    rw [pow_zero, Real.sqrt_one, inv_one, one_mul]
    rfl
  | succ m ih =>
    obtain ⟨k, hk⟩ := ih
    obtain ⟨T, ⟨r⟩⟩ := HaveRuler.exists_ruler k.T _ halfScale_pos
    refine ⟨k.extend _ r.admissible_replicate, ?_⟩
    intro A x hx t
    let y := k.j.map .gen x
    have := (ltwo hx).prob
    change charFun (displacement 0 (r.gen.repeatSq y)) t = _
    have hy : k.T.G.Convolution := (conv _).mpr inferInstance
    rw [← r.gen.repeatSq_zero (A := k.row A), Resize.repeatSq, Resize.repeatSq,
      r.gen.displacement_apply, charFun_map_mul, hy, dyadicConv_succ, convOrZero_eq_conv,
      charFun_conv, charFun_conv, hk hx, pow_succ, Real.sqrt_mul (by positivity),
      mul_inv, mul_assoc]
    rfl

theorem gaussian [Row.LimitTheory.{0}] [HaveUltra.{0,0}] [DyadicKMAPI.{0}]
    (conv : ConvolutionAPI.{0}) (S : Stage C n) :
    ∃ k : Candidate S, ∀ {A} {x : S.G A}, S.G.Centered x → IsGauss₀ (k.j.map .gen x) := by
  choose ks hk using replicate_n conv S
  let : (UFrame.mk UFrame.omega.ultra).CI := inferInstanceAs UFrame.omega.CI
  obtain ⟨k, ⟨U⟩⟩ := exists_ul UFrame.omega.ultra ks
  refine ⟨k, ?_⟩
  intro A x hx
  have := (ltwo hx).prob
  have ht := ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp
    (Gaussian.dyadic_iid (μ := dyadicConv (displacement 0 x))
      (fun i => by rw [dyadicConv_succ, convOrZero_eq_conv]) (ltwo hx))
  rw [IsGauss₀, dist_comm]
  refine (U.L.gen.row (U.track.row A)).rep_zero.gauss_of_charFun (U.seed .gen hx).rep _
    (fun t => ((ht t).mono_left UFrame.omega_le_atTop).congr ?_)
  intro i
  exact (charFun_map_mul _ _).trans (hk i hx t).symm

end OAI.NumberTheory.Langlands.LMS.Stage.Candidate
