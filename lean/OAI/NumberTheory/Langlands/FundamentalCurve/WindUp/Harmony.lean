module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindUp.Riff
import OAI.NumberTheory.Langlands.ED.Horizontal
import OAI.NumberTheory.Langlands.ED.Width.WidthBlockBasic

/-! # Incidence harmonics -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.WindUp

open ArithmeticIntersections Arith ED
open scoped Ac InnerProductSpace

open Renewal Width Filter Topology
variable [Division]
variable {d e : Type} [Fintype d] [Fintype e]
variable {R : Arith}
variable {s : Scalar R} {D : Set (Width d)} {E : Set (Width e)}
variable {A : Diagram d R.B} {T S : Diagram e R.B}

def chop {d e : Type} : Matrix (d ⊕ e) (d ⊕ e) ℂ →ₗ[ℂ] Matrix d d ℂ where
  toFun W := W.submatrix Sum.inl Sum.inl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

omit [Division] [Fintype d] [Fintype e] in
lemma chop_sumMat (W : Matrix d d ℂ) (V : Matrix e e ℂ) :
    chop (sumMat W V) = W := by rfl

omit [Division] [Fintype d] [Fintype e] in
lemma chop_dir (x : d → ℂ) (y : e → ℂ) :
    chop (dir (leftRow x) (rightRow y)) = 0 := by
  ext i j
  change star (0 : ℂ) * x j = 0
  simp

variable [Division.Laws] [PencilExtension.{0}] [R.Compatible] [DeviationAPI]
variable {ν c : ℝ}

namespace Riff

variable (h : Riff s E T S ν c)
include h

theorem wave (a : Line s D A) (W) :
    euler bdeg (joint D Set.univ) (s.prod D Set.univ A S) W =
      ν * euler brank (joint D E) (s.prod D E A T) W +
      (c - ν * brank (S 0)) * euler brank D A (chop W) := by
  have dx := (a.toFamily.prod h.toFamily).isRank
  have dy := (a.toFamily.prod (h.slot.family h.valid)).isDegree
  refine congrFun (dy.poly.ext_upper
    (((Poly.const (ν : ℂ)).mul dx.poly).add
      ((Poly.const (c - (ν : ℂ) * brank (S 0))).mul (a.isRank.poly.comp (.linear chop))))
    (pd_upper _) ?_) W
  intro U u
  have hx := pd_mem (a.upper.joint h.upper) (zero_mem_joint a.zero h.zero) u
  have hu := pd_mem a.upper a.zero (Positive.corner u Sum.inl_injective)
  rw [dy.eval (a.upper.joint_right_univ.mpr hu), dx.eval hx,
    show chop U.mat = (U.corner Sum.inl).mat from rfl, a.isRank.eval hu]
  exact_mod_cast h.pulse a u

theorem solo (V) :
    euler bdeg Set.univ S V = ν * euler brank E T V + (c - ν * brank (S 0)) := by
  have wave := h.wave h.toLine (sumMat 0 V)
  have b := h.slot.family h.valid
  rw [h.split_degree b (h.isBox b), h.split_rank h.toFamily (h.isBox h.toFamily),
    chop_sumMat, ← mat_zero, h.isRank.eval h.zero, h.isDegree.eval h.zero,
    h.degree_zero h.zero, Complex.ofReal_zero] at wave
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr h.rank_pos.ne')
  linear_combination wave

theorem vertical (hn : ν ≠ 0) : s.Vertical E T := by
  have b := h.slot.family h.valid
  refine ⟨h.pencil,h.upper,h.zero,h.neutral, (ν : ℂ)⁻¹ • b.isDegree.poly.diff 0, ?_⟩
  intro W
  apply mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hn)
  rw [mul_add, LinearMap.smul_apply, smul_eq_mul, mul_inv_cancel_left₀ (by exact_mod_cast hn)]
  have eq := b.degree_affine 0
  rw [map_zero, add_zero] at eq
  linear_combination b.degree_affine W - eq - h.solo W + h.solo 0

theorem gram_echo (x y : e → ℂ) :
    gram S x y = ((ν / brank (S 0) : ℝ) : ℂ) * vgram E T x y := by
  simp only [gram, dxy, h.solo, vgram, Complex.ofReal_div]
  ring

theorem anomaly_echo (a : Line s D A) (u v : d → ℂ) (x y : e → ℂ) :
    s.anomalyVH D A S u v x y =
      ((ν / brank (S 0) : ℝ) : ℂ) * s.anomalyVV D E A T u v x y := by
  simp only [Scalar.anomalyVH, Scalar.anomalyVV, anomaly, dxy, h.wave a,
    map_add, chop_dir, add_zero, Complex.ofReal_div]
  ring

theorem omega_echo (x y : e → ℂ) :
    s.homega S x y = ((ν / brank (S 0) : ℝ) : ℂ) * s.vomega E T x y := by
  unfold Scalar.homega Scalar.vomega
  split
  · rename_i n
    let b := Classical.choice n
    have a : Line s b.D b.A :=
      ⟨b.vertical.family h.valid,b.vertical.zero,b.vertical.neutral⟩
    dsimp only
    rw [h.anomaly_echo a, star_mul, Complex.star_def, Complex.conj_ofReal]
    ring
  · simp

end Riff
end OAI.NumberTheory.Langlands.FundamentalCurve.WindUp
