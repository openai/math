module

public import OAI.NumberTheory.Transcendence.MixedTate.AV.LineCode
public import OAI.NumberTheory.Transcendence.MixedTate.AV.Polar
public import OAI.NumberTheory.Transcendence.MixedTate.AV.CodeHol

/-!
# Theta normal form and Hermitian form of a line bundle

For a line bundle `L` on an AV we use a holomorphic frame pulled back
over the Lie algebra. We normalize it near the origin and prescribe
its multipliers in Appell–Humbert normal form: there is a Hermitian form
`H` (second slot linear) such that translation by a period `v`
multiplies the frame by

    c(v) exp H(v,z),   log |c(v)| = Re H(v,v) / 2.

Note the sign convention (multiplier of a frame, not descent datum):
dual-of-ample corresponds to positive definite `H`.

Here basic definitions and initial properties; existence and uniqueness
are proved separately for line bundles on AVs.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped ComplexConjugate

namespace OAI.NumberTheory.Transcendence.AGp

variable {k : Type} [Field k]

def expU (z : ℂ) : ℂˣ := Units.mk0 _ (Complex.exp_ne_zero z)
def logU (u : ℂˣ) : ℝ := Real.log ‖(u : ℂ)‖

@[simp] lemma val_expU (z : ℂ) : (expU z : ℂ) = Complex.exp z := rfl

lemma expU_add (z w : ℂ) : expU (z+w) = expU z * expU w := Units.ext (Complex.exp_add ..)
lemma expU_sub (z w : ℂ) : expU (z-w) = expU z / expU w := by ext; simp [Complex.exp_sub]
@[simp] lemma expU_zero : expU 0 = 1 := Units.ext Complex.exp_zero
@[simp] lemma expU_neg (z : ℂ) : expU (-z) = (expU z)⁻¹ := by ext; simp [Complex.exp_neg]
lemma expU_nat_mul (n : ℕ) (z : ℂ) : expU (n * z) = expU z ^ n := by
  ext; simp [Complex.exp_nat_mul]
lemma expU_int_mul (n : ℤ) (z : ℂ) : expU (n * z) = expU z ^ n := by
  ext; simp [Complex.exp_int_mul]

lemma expU_eq_one {z : ℂ} : expU z = 1 ↔ ∃ n : ℤ, z = n * tatePeriod := by
  rw [Units.ext_iff]
  exact Complex.exp_eq_one_iff

lemma logU_mul (u v : ℂˣ) : logU (u*v) = logU u + logU v := by
  simp [logU,Real.log_mul]
lemma logU_div (u v : ℂˣ) : logU (u/v) = logU u - logU v := by
  simp [logU,Real.log_div]

@[simp] lemma logU_expU (z : ℂ) : logU (expU z) = z.re := by simp [logU,Complex.norm_exp]

@[simp] lemma logU_one : logU 1 = 0 := by simp [logU]
@[simp] lemma logU_inv (u : ℂˣ) : logU u⁻¹ = - logU u := by simp [logU]
@[simp] lemma logU_pow (u : ℂˣ) (n : ℕ) : logU (u^n) = n * logU u := by
  simp [logU,Real.log_pow]
lemma exp_logU (u : ℂˣ) : Real.exp (logU u) = ‖(u:ℂ)‖ :=
  Real.exp_log (by simp)

/-- Holomorphic frame of a line. -/
def LineHol (X : SFT (Sp k)) {s : (Sp k).pt ℂ}
    {M : Type*} [TopologicalSpace M] [Analytic.Plots M] (L : X.X.Line)
    (x : M → X.pt s) (p : M → ℂˣ) (m : M) : Prop :=
  (lineCode X L).HolLift x (fun t => gmOf s (p t)) m

def expAlg (A : AGp (Sp k)) (s : (Sp k).pt ℂ) (z : A.Lie s) : A.alg.pt s :=
  A.rawEquiv s (A.exp s z)

/-- A normalized Appell–Humbert frame of a line bundle. -/
@[ext] structure Theta (A : AGp (Sp k)) (s : (Sp k).pt ℂ) (L : A.alg.X.Line) where
  H : A.Lie s →ₗ[ℝ] A.Lie s →ₗ[ℂ] ℂ
  symm (v w) : conj (H v w) = H w v
  p : A.Lie s → ℂˣ
  zero : p 0 = 1
  hol (z) : LineHol A.alg L (A.expAlg s) p z
  shift (z) (v) : v ∈ A.lattice s → p (z+v) = p z * p v * expU (H v z)
  abs (v) : v ∈ A.lattice s → logU (p v) = (H v v).re / 2

section
variable (A : AGp (Sp k)) (s : (Sp k).pt ℂ) (L : A.alg.X.Line)

open Classical in
/-- Hermitian form of a line bundle (via theta normal form). Defaults
to zero without existence of theta normal form. -/
def herm : A.Lie s →ₗ[ℝ] A.Lie s →ₗ[ℂ] ℂ :=
  if h : Nonempty (A.Theta s L) then h.some.H else 0

/-- Imaginary part of the Hermitian form, normalized to integral periods. -/
def curv : A.Lie s →ₗ[ℝ] A.Lie s →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ (fun v w => (A.herm s L v w).im / Real.pi)
    (by simp [add_div])
    (by simp [mul_div_assoc])
    (by simp [add_div])
    (by simp [mul_div_assoc])

variable {A s} (v w : A.Lie s)

lemma herm_symm : conj (A.herm s L v w) = A.herm s L w v := by
  unfold herm
  split
  · exact Theta.symm ..
  · simp

lemma herm_smul (c : ℂ) :
    A.herm s L (c • v) w = conj c * A.herm s L v w := by
  rw [← herm_symm,map_smul,smul_eq_mul,map_mul,herm_symm]

lemma curv_eq : A.curv s L v w = (A.herm s L v w).im / Real.pi := rfl

lemma herm_sub :
    A.herm s L v w - A.herm s L w v = tatePeriod * A.curv s L v w := by
  rw [← herm_symm L v,Complex.sub_conj,curv_eq]
  unfold tatePeriod
  push_cast
  field_simp

lemma herm_re :
    (A.herm s L v w).re = Real.pi * A.curv s L v (Complex.I • w) := by
  rw [curv_eq,map_smul,smul_eq_mul,Complex.I_mul_im]
  field_simp

lemma herm_im :
    (A.herm s L v w).im = Real.pi * A.curv s L v w := by
  rw [curv_eq]; field_simp

lemma curv_skew : A.curv s L v w = - A.curv s L w v := by
  rw [curv_eq,curv_eq,← herm_symm, Complex.conj_im,neg_div]

@[simp] lemma curv_alt : A.curv s L v v = 0 := by linarith [curv_skew L v v]

@[simp] lemma herm_I :
    A.herm s L (Complex.I • v) (Complex.I • w) = A.herm s L v w := by
  rw [herm_smul,map_smul,smul_eq_mul,← mul_assoc]; simp

@[simp] lemma curv_I :
    A.curv s L (Complex.I • v) (Complex.I • w) = A.curv s L v w := by
  rw [curv_eq,curv_eq,herm_I]

lemma herm_zero_iff : A.herm s L = 0 ↔ A.curv s L = 0 := by
  constructor
  · intro h; ext; simp [curv_eq,h]
  · intro h; ext; apply Complex.ext <;> simp [herm_re,herm_im,h]

lemma Theta.integral {L} (T : A.Theta s L)
    (hv : v ∈ A.lattice s) (hw : w ∈ A.lattice s) :
    ∃ n : ℤ, T.H v w - T.H w v = n * tatePeriod := by
  rw [← expU_eq_one, expU_sub, div_eq_one]
  apply mul_left_cancel (a := T.p w * T.p v)
  rw [← T.shift _ _ hv, mul_comm (T.p w), ← T.shift _ _ hw, add_comm]


lemma curv_integral (v w : A.lattice s) : ∃ n : ℤ, n = A.curv s L v w := by
  by_cases h : Nonempty (A.Theta s L)
  · obtain ⟨n,e⟩ := h.some.integral v w v.property w.property
    rw [← show A.herm s L = h.some.H from by simp [herm,h],
      herm_sub,mul_comm] at e
    refine ⟨n, Complex.ofReal_injective ?_⟩
    rw [Complex.ofReal_intCast]
    exact mul_right_cancel₀ Complex.two_pi_I_ne_zero e.symm
  · exact ⟨0, by simp [curv_eq,herm,h]⟩

lemma curv_rational (v w : A.latticeQ s) : ∃ q : ℚ, q = A.curv s L v w := by
  obtain ⟨m,hm,hv⟩ := mem_latticeQ.mp v.property
  obtain ⟨n,hn,hw⟩ := mem_latticeQ.mp w.property
  obtain ⟨a,e⟩ := curv_integral L ⟨_,hv⟩ ⟨_,hw⟩
  change _ = A.curv s L (m • v.val) (n • w.val) at e
  refine ⟨a / m / n, ?_⟩
  push_cast
  rw [e, map_nsmul, map_nsmul, LinearMap.smul_apply]
  simp only [nsmul_eq_mul]
  field_simp

end
end OAI.NumberTheory.Transcendence.AGp
