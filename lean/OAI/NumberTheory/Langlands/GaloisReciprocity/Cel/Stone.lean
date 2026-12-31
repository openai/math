module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Cel.Hilbert

/-!
# Two self-adjoint projections
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Cel

open Analysis.Langlands

open Reading ArithmeticIntersections _root_.MeasureTheory Set Function Filter Topology TimeGroup Multiplicative
open scoped Classical ENNReal NNReal Real ComplexConjugate InnerProductSpace ComplexOrder

variable {L : Lab}

/-- Self-adjoint idempotent of a given positive trace (= square norm). -/
structure Stone (z : Frame L) (c : ℝ) : Prop where
  square : z*z=z
  self : Frame.rev z = z
  mass : ‖z‖^2 = c
  pos : 0 < c

lemma Frame.trace_mul (f g : Frame L) : (f*g) 1 = (g*f) 1 := by
  rw [Frame.coe_mul,Frame.coe_mul,fuse,fuse,mulConv_eq_swap,mulConv_apply]
  simp [mul_comm]

namespace Stone

variable {z w : Frame L} {c : ℝ}

lemma twin (h : Stone z c) : Stone (star z) c where
  square := by rw [←Reading.conj_mul,h.square]
  self := calc
    _ = star (Frame.rev z) := Reading.ext _ _ fun _ => rfl
    _ = _ := by rw [h.self]
  mass := by rw [norm_star,h.mass]
  pos := h.pos

lemma inner (h : Stone z c) (f : Frame L) : ⟪z,f⟫_ℂ = (z*f) 1 := by
  rw [←Frame.rev_inner,h.self]

lemma inner_sum (h : Stone z c) (f : Frame L) :
    ⟪z,z*f+f*z⟫_ℂ = ⟪z,f⟫_ℂ + ⟪z,f⟫_ℂ := by
  rw [inner_add_right,h.inner,h.inner,h.inner,← mul_assoc,h.square,
    ← mul_assoc, Frame.trace_mul (z*f),← mul_assoc,h.square]

lemma overlap (h : Stone z c) (k : Stone w c) :
    RCLike.re ⟪z,w⟫_ℂ = ‖z*w‖^2 := by
  rw [←inner_self_eq_norm_sq (𝕜 := ℂ), h.inner,←Frame.rev_inner,Frame.rev_mul,k.self,h.self,
      ←mul_assoc, mul_assoc w,h.square,Frame.trace_mul (w*z),←mul_assoc,k.square,Frame.trace_mul]

lemma fourth (h : Stone z c) (k : Stone w c) :
    0 < ‖z+w‖^2 ∧ (‖z+w‖^2)^2 ≤ 2*c*‖(z+w)*(z+w)‖^2 := by
  have hz := norm_add_sq (𝕜 := ℂ) z w
  rw [h.mass,k.mass] at hz
  have hp : 0 ≤ RCLike.re ⟪z,w⟫_ℂ := by rw [h.overlap k]; positivity
  have hc := h.pos
  constructor
  · linarith
  have hi : RCLike.re ⟪z,w⟫_ℂ ≤ c :=
    (re_inner_le_norm (𝕜 := ℂ) z w).trans (by nlinarith [h.mass,k.mass])
  have ht : 2*c+10*RCLike.re ⟪z,w⟫_ℂ ≤ ‖(z+w)*(z+w)‖^2 := by
    rw [add_mul, mul_add,mul_add,h.square,k.square,
      show z + z*w + (w*z+w) = z+w+(z*w+w*z) by abel,
      norm_add_sq (𝕜 := ℂ),hz, inner_add_left,h.inner_sum,
      add_comm (z*w),k.inner_sum]
    simp only [map_add, inner_re_symm (𝕜 := ℂ) w z]
    linarith [sq_nonneg ‖w*z+z*w‖]
  rw [hz]
  nlinarith

lemma of_trace (hm : z*z=z) (hs : Frame.rev z = z)
    (he : z 1 = c) (hc : 0 < c) : Stone z c :=
  ⟨hm,hs,by rw [←inner_self_eq_norm_sq (𝕜 := ℂ), ← Frame.rev_inner, hs,hm,he]; rfl,hc⟩

end Stone

lemma Mode.stone_unit (i : Mode L) : Stone i.e i.peak :=
  ⟨i.square,i.rev_e,i.norm_e_sq,i.peak_pos⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Cel
