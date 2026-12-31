module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Axis

/-!
# The duplication plane

Vector geometry used in the singleton response argument. A pair of
independent wires satisfying the Gaussian orthogonality equation
has the form `z+s•f`, `z-t•f`. We use selective scaling of `z` and
`f` to turn this into an exactly orthogonal pair.
-/

@[expose] public section

noncomputable section

open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

/-- Orthogonal splitting in the duplication plane. -/
structure Twins (ι : Type) [Fintype ι] where
  z : Vec ι
  f : Vec ι
  hz : z ≠ 0
  hf : ‖f‖ = 1
  orth : ⟪z, f⟫_ℂ = 0
  s : ℝ
  t : ℝ
  mul : s * t = 1 + ‖z‖ ^ 2

variable {ι : Type} [Fintype ι]

namespace Twins

private lemma ir (x y : Vec ι) (u : ℝ) :
    ⟪x, u • y⟫_ℂ = (u : ℂ) * ⟪x, y⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_right]

private lemma il (x y : Vec ι) (u : ℝ) :
    ⟪u • x, y⟫_ℂ = (u : ℂ) * ⟪x, y⟫_ℂ := by
  rw [← Complex.coe_smul, inner_smul_left, Complex.conj_ofReal]

private lemma inner_two (z f : Vec ι) (ho : ⟪z, f⟫_ℂ = 0) (hf : ‖f‖ = 1) (s t : ℝ) :
    ⟪z + s • f, z + t • f⟫_ℂ = ((‖z‖ ^ 2 + s * t : ℝ) : ℂ) := by
  simp only [inner_add_left, inner_add_right, il, ir,
    ho, inner_eq_zero_symm.mpr ho, inner_self_eq_norm_sq_to_K, hf]
  push_cast
  ring!

variable (w : Twins ι)

def a : ℝ := ‖w.z‖ ^ 2

def atLeg (u : ℝ) : Vec ι := w.z + u • w.f

def x : Vec ι := w.atLeg w.s
def y : Vec ι := w.atLeg (-w.t)

lemma a_pos : 0 < w.a := pow_pos (norm_pos_iff.mpr w.hz) 2

lemma orth' : ⟪w.f, w.z⟫_ℂ = 0 := inner_eq_zero_symm.mpr w.orth

lemma orth_xy : 1 + ⟪w.x, w.y⟫_ℂ = 0 := by
  rw [x, y, atLeg, atLeg, inner_two _ _ w.orth w.hf, mul_neg, w.mul]
  push_cast; ring

lemma sq_atLeg (u) : ‖w.atLeg u‖ ^ 2 = w.a + u ^ 2 := by
  rw [atLeg, a, orth_sum_sq (by rw [ir, w.orth, mul_zero]), norm_smul, w.hf,
    mul_one, Real.norm_eq_abs, sq_abs]

lemma atLeg_ne (u) : w.atLeg u ≠ 0 := by
  intro h
  have hs := w.sq_atLeg u
  rw [h, norm_zero] at hs
  nlinarith [w.a_pos]

lemma x_ne : w.x ≠ 0 := w.atLeg_ne _
lemma y_ne : w.y ≠ 0 := w.atLeg_ne _

lemma s_sq_pos : 0 < w.s ^ 2 := by
  refine sq_pos_of_ne_zero ?_
  intro h
  have := w.mul
  rw [h] at this
  nlinarith

lemma independent : LinearIndependent ℂ ![w.z, w.f] := by
  rw [linearIndependent_fin2]
  refine ⟨unit_ne w.hf, fun u h ↦ ?_⟩
  change u • w.f = w.z at h
  have hz := w.orth
  rw [← h, inner_smul_left, inner_self_eq_one_of_norm_eq_one w.hf, mul_one] at hz
  have : u = 0 := by simpa using hz
  rw [this, zero_smul] at h
  exact w.hz h.symm

section
variable [DecidableEq ι]

lemma move_f (u r : ℝ) :
    moveAx w.f r (w.atLeg u) = w.atLeg (u * Real.exp r) := by
  rw [atLeg, map_add, moveAx_orth w.hf w.orth', ← Complex.coe_smul, map_smul, Complex.coe_smul,
    moveAx_self w.hf, smul_smul, atLeg]

lemma move_chain {e : Vec ι} {c : ℝ} (he : ‖e‖ = 1) (hc : c ≠ 0)
    (hz : w.z = c • e) (r l u : ℝ) :
    moveAx e r (moveAx w.f (r + l) (w.atLeg u)) =
      Real.exp r • w.atLeg (u * Real.exp l) := by
  have ho := w.orth
  rw [hz, il] at ho
  have ho' := (mul_eq_zero.mp ho).resolve_left (Complex.ofReal_ne_zero.mpr hc)
  rw [w.move_f, atLeg, atLeg, hz, map_add, smul_add]
  congr 1
  · rw [← Complex.coe_smul, map_smul, Complex.coe_smul, moveAx_self he, smul_comm,
      Complex.coe_smul]
  · rw [← Complex.coe_smul, map_smul, Complex.coe_smul, moveAx_orth he ho',
      smul_smul, Real.exp_add, mul_left_comm]

end

/-- Adjusting the relative scale makes the two wires orthogonal. -/
lemma ortho_adjust {l} (hl : variance l * (1 + w.a) = w.a) :
    ⟪w.atLeg (w.s * Real.exp l), w.atLeg (-w.t * Real.exp l)⟫_ℂ = 0 := by
  rw [atLeg, atLeg, inner_two _ _ w.orth w.hf, Complex.ofReal_eq_zero, neg_mul, mul_neg,
    mul_mul_mul_comm, w.mul, ← pow_two, sq_exp]
  unfold a at hl
  linarith

lemma sq_adjust (u l : ℝ) :
    ‖w.atLeg (u * Real.exp l)‖ ^ 2 = w.a + variance l * u ^ 2 := by
  rw [sq_atLeg, mul_pow, sq_exp, mul_comm (u ^ 2)]

lemma exists_adjust : ∃ l, variance l * (1 + w.a) = w.a :=
  ⟨scale (w.a / (1 + w.a)), by
    have := w.a_pos
    rw [variance_scale (by positivity), div_mul_cancel₀ _ (by positivity)]⟩

lemma exists_pair {x y : Vec ι}
    (hli : LinearIndependent ℂ ![x, y]) (hxy : 1 + ⟪x, y⟫_ℂ = 0) :
    ∃ w : Twins ι, w.x = x ∧ w.y = y := by
  have hxy' : x - y ≠ 0 := sub_ne_zero.mpr (fun h ↦
    (show ![x, y] (0:Fin 2) ≠ ![x, y] 1 from hli.injective.ne (by decide)) h)
  let d := ‖x - y‖
  have hd : d ≠ 0 := norm_ne_zero_iff.mpr hxy'
  let f := d⁻¹ • (x - y)
  have hf : ‖f‖ = 1 := by simp [f, d, norm_smul, hxy']
  let s := d⁻¹ * (‖x‖ ^ 2 + 1)
  have hs : ⟪x, f⟫_ℂ = (s : ℂ) := by
    dsimp only [f,s]
    rw [ir, inner_sub_right, inner_self_eq_norm_sq_to_K,
      show ⟪x, y⟫_ℂ = -1 by linear_combination hxy, sub_neg_eq_add]
    push_cast; rfl
  let z := x - s • f
  have ho : ⟪z, f⟫_ℂ = 0 := by
    dsimp only [z]
    rw [inner_sub_left, hs, il, inner_self_eq_one_of_norm_eq_one hf, mul_one, sub_self]
  let t := d - s
  have hx : z + s • f = x := sub_add_cancel ..
  have hy : z + -t • f = y := by
    have e : d • f = x - y := smul_inv_smul₀ hd _
    rw [show -t = s - d from neg_sub d s, sub_smul, ← add_sub_assoc, hx, e,
      sub_sub_cancel]
  have hm : s * t = 1 + ‖z‖ ^ 2 := by
    rw [← hx, ← hy, inner_two _ _ ho hf] at hxy
    rw [← Complex.ofReal_one, ← Complex.ofReal_add, Complex.ofReal_eq_zero, mul_neg] at hxy
    linarith
  have ht : -t ≠ 0 := by
    apply neg_ne_zero.mpr
    intro h
    rw [h, mul_zero] at hm
    nlinarith
  have hz : z ≠ 0 := by
    intro h
    rw [h, zero_add] at hx hy
    apply (linearIndependent_fin2.mp hli).2 ((s / -t : ℝ) : ℂ)
    change _ • y = x
    rw [← hy, ← hx, Complex.coe_smul, smul_smul, div_mul_cancel₀ _ ht]
  exact ⟨⟨z, f, hz, hf, ho, s, t, hm⟩, hx, hy⟩

open scoped InnerProductSpace

lemma exists_left (hdim : 2 ≤ Fintype.card ι) {x : Vec ι} (hx : x ≠ 0) :
    ∃ w : Twins ι, w.x = x := by
  have h : (ℂ ∙ x)ᗮ ≠ ⊥ := by
    intro h
    have := Submodule.finrank_add_finrank_orthogonal (ℂ ∙ x)
    rw [h, finrank_span_singleton hx, finrank_bot, finrank_euclideanSpace] at this
    omega
  obtain ⟨e, he, he'⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
  have ho : ⟪x, e⟫_ℂ = 0 := he x (Submodule.mem_span_singleton_self x)
  let y := (-(⟪x, x⟫_ℂ)⁻¹) • x + e
  have hxy : 1 + ⟪x, y⟫_ℂ = 0 := by
    unfold y
    rw [inner_add_right, inner_smul_right, ho,
      neg_mul, inv_mul_cancel₀ (mt inner_self_eq_zero.mp hx), add_zero, add_neg_cancel]
  have hli : LinearIndependent ℂ ![x, y] := by
    rw [linearIndependent_fin2]
    change y ≠ 0 ∧ ∀ c : ℂ, c • y ≠ x
    constructor
    · intro h
      rw [h, inner_zero_right, add_zero] at hxy
      exact one_ne_zero hxy
    · intro c hc
      have ne : c ≠ 0 := by
        rintro rfl
        rw [zero_smul] at hc
        exact hx hc.symm
      have hi : ⟪c • y, e⟫_ℂ = 0 := by rw [hc, ho]
      dsimp only [y] at hi
      rw [inner_smul_left, inner_add_left, inner_smul_left, ho, mul_zero, zero_add] at hi
      exact (mul_ne_zero (by simp [ne]) (mt inner_self_eq_zero.mp he')) hi
  obtain ⟨w, hx, _⟩ := exists_pair hli hxy
  exact ⟨w, hx⟩

lemma exists_sizes (hdim : 2 ≤ Fintype.card ι)
    {a s t : ℝ} (ha : 0 < a) (hst : s * t = 1 + a) :
    ∃ w : Twins ι, w.a = a ∧ w.s = s ∧ w.t = t := by
  obtain ⟨g⟩ : Nonempty (Fin 2 ↪ ι) :=
    Function.Embedding.nonempty_of_card_le (by simpa)
  have h := (EuclideanSpace.basisFun ι ℂ).orthonormal
  let e := EuclideanSpace.basisFun ι ℂ (g 0)
  let f := EuclideanSpace.basisFun ι ℂ (g 1)
  have he : ‖e‖ = 1 := h.norm_eq_one _
  have ho : ⟪e, f⟫_ℂ = 0 := h.inner_eq_zero (g.injective.ne (by decide))
  let z := Real.sqrt a • e
  have hz : z ≠ 0 := smul_ne_zero (Real.sqrt_pos.mpr ha).ne' (unit_ne he)
  have ho' : ⟪z, f⟫_ℂ = 0 := by unfold z; rw [il, ho, mul_zero]
  have hz' : ‖z‖ ^ 2 = a := by
    unfold z
    rw [norm_smul, he, mul_one, Real.norm_eq_abs, sq_abs, Real.sq_sqrt ha.le]
  exact ⟨⟨z, f, hz, h.norm_eq_one _, ho', s, t, by rw [hst, hz']⟩, hz', rfl, rfl⟩

end Twins
end OAI.NumberTheory.Langlands.GaloisReciprocity.Response
