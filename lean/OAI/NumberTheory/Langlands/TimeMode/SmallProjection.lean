module

public import OAI.NumberTheory.Langlands.TimeMode.ModeAlg
public import OAI.NumberTheory.Langlands.TimeMode.ModeCost
public import OAI.NumberTheory.Langlands.FourierConj

/-!
# Symmetrizing a rank-one projection

Given a selector property for a mode, produce a low-rank projection
in its real algebra. For a self-dual pair use the join of a rank-one
projection and its conjugate, avoiding classification of real types.
-/

public section

namespace OAI.NumberTheory.Langlands.TimeMode

open URep
open scoped Matrix ComplexConjugate Analysis.Langlands.Frobenius

variable {G : Type*} [Group G] [TopologicalSpace G]
  {p : TimeMode G} {A B : p.urep.Mat}

lemma SelfDual.conj_char (h : p.SelfDual) (z) : conj (p.char z) = p.char z := by
  apply Complex.ext <;> simp [h z]

lemma add_mem_alg (h : p.urep.ConjPair p.urep A B) : A + B ∈ p.alg := by
  induction h with
  | gen z c =>
    have e : c + conj c = ((c.re + c.re : ℝ) : ℂ) := by apply Complex.ext <;> simp
    rw [← add_smul, e, Complex.coe_smul]
    exact p.alg.smul_mem (p.ρ_mem_alg z) _
  | add _ _ ih jh => rw [add_add_add_comm]; exact add_mem ih jh

lemma conjPair_self (h : A ∈ p.alg) : p.urep.ConjPair p.urep A A := by
  change A ∈ Submodule.span ℝ (Set.range p.ρ) at h
  induction h using Submodule.span_induction with
  | mem _ hx => obtain ⟨x, rfl⟩ := hx; exact ConjPair.ρ _
  | zero => exact .zero
  | add _ _ _ _ ih jh => exact ih.add jh
  | smul _ _ _ ih => exact ih.ofReal_smul _

private lemma join_projection (hc : p.SelfDual) (e f : p.urep.Mat)
    (h : p.urep.ConjPair p.urep e f)
    (he : e * e = e) (se : star e = e) (te : e.trace = 1)
    (a : ℝ) (ha : e * f * e = a • e) (ta : (e * f).trace = a) :
    ∃ x ∈ p.alg, star x = x ∧ x * x = x ∧ (x.trace = 1 ∨ x.trace = 2) := by
  have hf := h.mul h
  rw [he] at hf
  have hf : f * f = f := ConjPair.right_unique hc.conj_char hf h
  have sf := h.star
  rw [se] at sf
  have sf : star f = f := ConjPair.right_unique hc.conj_char sf h
  have tf : f.trace = 1 := by rw [← h.trace hc.conj_char, te, map_one]
  have hb := (h.mul h.symm).mul h
  rw [ha] at hb
  have hb : f * e * f = a • f := ConjPair.right_unique hc.conj_char hb (h.ofReal_smul a)
  let y := (e - f) * (e - f)
  have yy : y = e + f - (e * f + f * e) := by
    unfold y
    rw [sub_mul, mul_sub, mul_sub, he, hf]
    abel
  have sy : star y = y := by simp only [y, star_mul, star_sub, se, sf]
  have ty : y.trace = ↑(2 * (1 - a) : ℝ) := by
    rw [yy, Matrix.trace_sub, Matrix.trace_add, Matrix.trace_add, te, tf,
      Matrix.trace_mul_comm f, ta]
    push_cast
    ring
  by_cases hz : 1 - a = 0
  · have norm : (‖e - f‖ : ℂ) ^ 2 = 0 := by
      rw [← trace_star_eq_sq, star_sub, se, sf, ty, hz, mul_zero, Complex.ofReal_zero]
    have z : ‖e - f‖ = 0 := by exact_mod_cast sq_eq_zero_iff.mp norm
    have ef := sub_eq_zero.mp (norm_eq_zero.mp z)
    subst f
    have me := add_mem_alg h
    rw [← two_smul ℝ e] at me
    refine ⟨e, ?_, se, he, .inl te⟩
    convert p.alg.smul_mem me (2 : ℝ)⁻¹ using 1
    rw [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)]
  have ye : y * e = (1 - a) • e := by
    rw [yy, sub_mul, add_mul, add_mul, he, ha, mul_assoc f e e, he, sub_smul, one_smul]
    abel
  have yf : y * f = (1 - a) • f := by
    rw [yy, sub_mul, add_mul, add_mul, hf, hb, mul_assoc e f f, hf, sub_smul, one_smul]
    abel
  have law : y * y = (1 - a) • y := by
    rw [show y * y = y * ((e - f) * (e - f)) from rfl, ← mul_assoc,
      mul_sub y, ye, yf, ← smul_sub, smul_mul_assoc]
  refine ⟨(1 - a)⁻¹ • y, p.alg.smul_mem ?_ _, ?_, ?_, .inr ?_⟩
  · rw [yy]
    exact sub_mem (add_mem_alg h) (add_mem_alg (h.mul h.symm))
  · rw [star_smul, star_trivial, sy]
  · rw [smul_mul_assoc, mul_smul_comm, law, inv_smul_smul₀ hz]
  · rw [Matrix.trace_smul, ty, Complex.real_smul, ← Complex.ofReal_mul, mul_left_comm,
      inv_mul_cancel₀ hz, mul_one, Complex.ofReal_ofNat]

/-- Low-rank projection from a selector. -/
theorem small_projection_of_selector (hd : 0 < p.dim)
    (sel : ∀ A : p.Mat, ∃ B, p.urep.ConjPair p.urep A B ∧ (¬p.SelfDual → B = 0)) :
    ∃ x ∈ p.alg, star x = x ∧ x * x = x ∧
      (x.trace = 1 ∨ (p.SelfDual ∧ x.trace = 2)) := by
  let i : Fin p.urep.dim := ⟨0, hd⟩
  let e : p.urep.Mat := Matrix.single i i 1
  have he : e * e = e := by rw [Matrix.single_mul_single_same, one_mul]
  have se : star e = e := by
    rw [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]
  have te : e.trace = 1 := by simp [e]
  obtain ⟨f, h, hf⟩ := sel e
  by_cases hc : p.SelfDual
  · have hs := h.star
    rw [se] at hs
    have eq : star f = f := ConjPair.right_unique hc.conj_char hs h
    have real : ((f i i).re : ℂ) = f i i := by
      exact Complex.conj_eq_iff_re.mp (congrArg (fun x => x i i) eq)
    obtain ⟨x, mx, sx, xx, tx⟩ := join_projection hc e f h he se te (f i i).re
      (by rw [Matrix.single_mul_mul_single, Matrix.smul_single, Complex.real_smul,
        real, one_mul]) (by rw [Matrix.trace_single_mul, one_smul, real])
    exact ⟨x, mx, sx, xx, tx.imp_right (And.intro hc)⟩
  · exact ⟨e, by simpa [hf hc] using add_mem_alg h, se, he, .inl te⟩

end OAI.NumberTheory.Langlands.TimeMode
