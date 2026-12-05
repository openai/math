module
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import OAI.Yamabe.Monopole.SpinorAct
public import OAI.Yamabe.Monopole.GaugeCoveringGroup
import Mathlib.Tactic.LinearCombination

namespace OAI

/-!
# Tensor product gauge representation
-/

public noncomputable section
namespace Yamabe.Monopole.Spinor

open scoped Matrix Quaternion ComplexConjugate

/-! ## Symmetric square -/

/-- Normalized symmetric square, acting on the coordinates
`(x², √2xy, y²)` of a pure square. -/
@[expose] def square (A : M₂) : M₃ :=
  let a := A 0 0; let b := A 0 1; let c := A 1 0; let d := A 1 1
  let r := (Real.sqrt 2 : ℂ)
  !![a*a, r*(a*b), b*b;
     r*(a*c), a*d+b*c, r*(b*d);
     c*c, r*(c*d), d*d]

/-- Pure square. -/
@[expose] def ver (u : Fin 2 → ℂ) : Fin 3 → ℂ :=
  ![u 0 ^ 2, Real.sqrt 2 * (u 0 * u 1), u 1 ^ 2]

theorem square_ver (A : M₂) (u : Fin 2 → ℂ) : square A *ᵥ ver u = ver (A *ᵥ u) := by
  have h : (Real.sqrt 2 : ℂ)^2 = 2 := by norm_cast; simp
  funext i
  fin_cases i <;>
    simp [square, ver, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.sum_univ_three]
  · linear_combination (A 0 0 * A 0 1 * u 0 * u 1) * h
  · ring
  · linear_combination (A 1 0 * A 1 1 * u 0 * u 1) * h

theorem ver_ext {S T : M₃} (h : ∀ u, S *ᵥ ver u = T *ᵥ ver u) : S = T := by
  apply Matrix.ext
  intro i k
  have h0 := congrFun (h ![1,0]) i
  have h2 := congrFun (h ![0,1]) i
  have h1 := congrFun (h ![1,1]) i
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, ver] at h0 h2 h1
  have hr : (Real.sqrt 2 : ℂ) ≠ 0 := by norm_cast; positivity
  simp [h0, h2, hr] at h1
  fin_cases k
  · exact h0
  · exact h1
  · exact h2

@[simp] theorem square_one : square 1 = 1 := by
  apply ver_ext
  simp [square_ver]

theorem square_mul (A B : M₂) : square (A*B) = square A * square B := by
  apply ver_ext
  simp [← Matrix.mulVec_mulVec, square_ver]

theorem square_adj (A : M₂) : (square A)ᴴ = square Aᴴ := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [square, mul_comm]

theorem square_neg (A : M₂) : square (-A) = square A := by
  simp [square]

private theorem square_flip (g : Sp1) : FlipReal ![1,-1,1] (square (Sp1.mat g)) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp [square] <;> ring

private theorem mat_adj (g : Sp1) : (Sp1.mat g)ᴴ = Sp1.mat (g⁻¹) := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp

private theorem mat_flip (g : Sp1) : FlipReal ![1,-1] (Sp1.mat g) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp

@[expose] def diagEntry (z : Circle) : Fin 2 → ℂ := ![z, conj (z : ℂ)]

theorem mat_diag (z : Circle) : Sp1.mat (Sp1.diag z) = Matrix.diagonal (diagEntry z) := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp [diagEntry]

private theorem diagEntry_flip (z : Circle) :
    FlipReal (fun _ => 1) (Sp1.mat (Sp1.diag z)) := by
  intro i k
  fin_cases i <;> fin_cases k <;> simp

@[simp] theorem tensor_one : tensor 1 1 1 1 1 = 1 := by
  apply Matrix.ext
  rintro (⟨a,b,c⟩ | ⟨a,b,d⟩) (⟨u,v,w⟩ | ⟨u,v,w⟩) <;>
    simp [Matrix.one_apply, ite_and] <;> split_ifs <;> rfl

private theorem prod3 {I J K : Type} [Fintype I] [Fintype J] [Fintype K]
    (a a' : I → ℂ) (b b' : J → ℂ) (c c' : K → ℂ) :
    (∑ i, a i * a' i) * (∑ j, b j * b' j) * (∑ k, c k * c' k) =
      ∑ x : I × J × K,
        a x.1 * b x.2.1 * c x.2.2 * (a' x.1 * b' x.2.1 * c' x.2.2) := by
  rw [mul_assoc]
  simp only [Finset.sum_mul, Fintype.sum_prod_type]
  simp only [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => ?_
  ac_rfl

theorem tensor_mul (A B C D A' B' C' D' : M₂) (S S' : M₃) :
    tensor (A*A') (B*B') (C*C') (S*S') (D*D') =
      tensor A B C S D * tensor A' B' C' S' D' := by
  apply Matrix.ext
  rintro (i|i) (j|j) <;> simp only [tensor_ll, tensor_lr, tensor_rl, tensor_rr,
    Matrix.mul_apply, Fintype.sum_sum_type, zero_mul, mul_zero, Finset.sum_const_zero,
    add_zero, zero_add]
  · exact prod3 _ (fun k => A' k _) _ (fun k => B' k _) _ (fun k => C' k _)
  · exact prod3 _ (fun k => A' k _) _ (fun k => S' k _) _ (fun k => D' k _)

@[simp] theorem operator_one : operator 1 = 1 := by
  ext v i : 2
  simp [-Fintype.sum_sum_type, operator_apply, Matrix.one_apply]

theorem operator_mul (A B : Mat) : operator (A*B) = operator A * operator B := by
  ext v i : 2
  change _ = operator A (operator B v) i
  simp only [operator_apply, Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, mul_assoc]
  rw [Finset.sum_comm]

theorem operator_injective : Function.Injective operator := by
  intro A B h
  apply Matrix.ext; intro i k
  have := congrArg (fun f : Spinor →L[ℝ] Spinor => f (basis k) i) h
  simpa [-Fintype.sum_sum_type, operator_apply] using this

/-! ## Kernel of the action -/

/-- Action matrix in four factor coordinates. -/
@[expose] def four (p q r : Sp1) (z : Circle) : Mat :=
  tensor (Sp1.mat p) (Sp1.mat q) (Sp1.mat r)
    (square (Sp1.mat q)) (Sp1.mat (Sp1.diag z))

private theorem real_sign {p : Sp1} (hb : p.b = 0) (ha : conj p.a = p.a) :
    p = 1 ∨ p = -1 := by
  have h : p.a ^ 2 = 1 := by simpa [ha, hb, sq] using p.ab_unit
  rcases sq_eq_one_iff.mp h with h|h
  · left; apply Sp1.ext_ab <;> simp [hb,h]
  · right; apply Sp1.ext_ab <;> simp [hb,h]

theorem four_kernel {p q r : Sp1} {z : Circle} (h : four p q r z = 1) :
    (p = 1 ∧ q = 1 ∧ r = 1 ∧ z = 1) ∨
    (p = -1 ∧ q = 1 ∧ r = -1 ∧ z = -1) ∨
    (p = 1 ∧ q = -1 ∧ r = -1 ∧ z = 1) ∨
    (p = -1 ∧ q = -1 ∧ r = 1 ∧ z = -1) := by
  have tri_eq (a b c u v w : Fin 2) :
      Sp1.mat p a u * Sp1.mat q b v * Sp1.mat r c w =
        if a = u ∧ b = v ∧ c = w then 1 else 0 := by
    simpa [four, Matrix.one_apply] using
      congrArg (fun M : Mat => M (.inl (a,b,c)) (.inl (u,v,w))) h
  have h1 : p.a * q.a * r.a = 1 := by simpa using tri_eq 0 0 0 0 0 0
  have hz : p.a * (q.a*q.a) * (z : ℂ) = 1 := by
    simpa [four, square] using
      congrArg (fun M : Mat => M (.inr (0,0,0)) (.inr (0,0,0))) h
  obtain ⟨hp,hq,hr⟩ : p.a ≠ 0 ∧ q.a ≠ 0 ∧ r.a ≠ 0 := by
    simpa [and_assoc] using (ne_zero_of_eq_one h1)
  have sp : p = 1 ∨ p = -1 := by
    apply real_sign
    · simpa [hq,hr] using tri_eq 0 0 0 1 0 0
    apply mul_right_cancel₀ hq
    apply mul_right_cancel₀ hr
    rw [h1]
    simpa using tri_eq 1 0 0 1 0 0
  have sq' : q = 1 ∨ q = -1 := by
    apply real_sign
    · simpa [hp,hr] using tri_eq 0 0 0 0 1 0
    apply mul_left_cancel₀ hp
    apply mul_right_cancel₀ hr
    rw [h1]
    simpa using tri_eq 0 1 0 0 1 0
  have hb : r.b = 0 := by simpa [hp,hq] using tri_eq 0 0 0 0 0 1
  rcases sp with rfl|rfl <;> rcases sq' with rfl|rfl
  · left; refine ⟨rfl, rfl, Sp1.ext_ab ?_ (by simp [hb]), Circle.ext ?_⟩
    · simpa using h1
    · simpa using hz
  · right; right; left; refine ⟨rfl, rfl, Sp1.ext_ab ?_ (by simp [hb]), Circle.ext ?_⟩
    · simpa [neg_eq_iff_eq_neg] using h1
    · simpa using hz
  · right; left; refine ⟨rfl, rfl, Sp1.ext_ab ?_ (by simp [hb]), Circle.ext ?_⟩
    · simpa [neg_eq_iff_eq_neg] using h1
    · simpa [neg_eq_iff_eq_neg] using hz
  · right; right; right; refine ⟨rfl, rfl, Sp1.ext_ab ?_ (by simp [hb]), Circle.ext ?_⟩
    · simpa using h1
    · simpa [neg_eq_iff_eq_neg] using hz

private theorem mat_sign : Sp1.mat (-1) = -1 := by
  apply Matrix.ext; intro i k
  fin_cases i <;> fin_cases k <;> simp

private theorem diag_sign : Sp1.diag (-1) = -1 := by
  apply Sp1.ext_ab <;> simp

theorem four_k1 : four (-1) 1 (-1) (-1) = 1 := by
  simp only [four, diag_sign, map_one, mat_sign, square_one]
  refine Eq.trans ?_ tensor_one
  apply Matrix.ext; rintro (i|i) (j|j) <;> simp [-tensor_one]

theorem four_k2 : four 1 (-1) (-1) 1 = 1 := by
  simp only [four, map_one, mat_sign, square_neg, square_one]
  refine Eq.trans ?_ tensor_one
  apply Matrix.ext; rintro (i|i) (j|j) <;> simp [-tensor_one]

theorem four_z : four (-1) (-1) (-1) 1 = -1 := by
  simp only [four, map_one, mat_sign, square_neg, square_one]
  refine Eq.trans ?_ (congrArg Neg.neg tensor_one)
  apply Matrix.ext; rintro (i|i) (j|j) <;> simp [-tensor_one]

/-! ## Action -/

open CoveringGaugeGroup (pr last)

def gaugeMatrix : CoveringGaugeGroup →* Mat where
  toFun g := four (pr 0 g) (pr 1 g) (pr 2 g) (last g)
  map_one' := by simp [four]
  map_mul' g h := by simp only [four, map_mul, square_mul, tensor_mul]

theorem gaugeMatrix_apply (g : CoveringGaugeGroup) :
    gaugeMatrix g = four (pr 0 g) (pr 1 g) (pr 2 g) (last g) := by rfl

theorem gaugeMatrix_adj (g : CoveringGaugeGroup) :
    (gaugeMatrix g)ᴴ = gaugeMatrix (g⁻¹) := by
  simp only [gaugeMatrix_apply, four, tensor_adjoint, square_adj, mat_adj, map_inv]

private def gaugeOp : CoveringGaugeGroup →* Spinor →L[ℝ] Spinor where
  toFun g := operator (gaugeMatrix g)
  map_one' := by rw [map_one, operator_one]
  map_mul' g h := by rw [map_mul, operator_mul]

/-- Algebraic action. Bundled as a smooth hom in `Lift`. -/
def gaugeLift0 : CoveringGaugeGroup →* (Spinor ≃L[ℝ] Spinor) :=
  (ContinuousLinearEquiv.unitsEquiv ℝ Spinor).toMonoidHom.comp gaugeOp.toHomUnits

theorem gaugeLift0_def (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift0 g v = operator (gaugeMatrix g) v := by rfl

theorem gaugeLift0_smul (g : CoveringGaugeGroup) (z : ℂ) (v : Spinor) :
    gaugeLift0 g (z • v) = z • gaugeLift0 g v := operator_smul ..

theorem gaugeLift0_j (g : CoveringGaugeGroup) (v : Spinor) :
    gaugeLift0 g (j v) = j (gaugeLift0 g v) := by
  rw [gaugeLift0_def, gaugeLift0_def, gaugeMatrix_apply]
  exact commutesJ_tensor (mat_flip _) (mat_flip _) (mat_flip _) (square_flip _) (diagEntry_flip _) v

theorem inner_gaugeLift0 (g : CoveringGaugeGroup) (v w : Spinor) :
    inner ℂ (gaugeLift0 g v) (gaugeLift0 g w) = inner ℂ v w := by
  rw [gaugeLift0_def, gaugeLift0_def, inner_operator, gaugeMatrix_adj]
  have e : operator (gaugeMatrix g⁻¹) * operator (gaugeMatrix g) = 1 := by
    rw [← operator_mul, ← map_mul, inv_mul_cancel, map_one, operator_one]
  change inner ℂ v ((operator (gaugeMatrix g⁻¹) * operator (gaugeMatrix g)) w) = _
  rw [e]; rfl

theorem gaugeLift0_inl (g : CoveringGaugeGroup) (v : Spinor) (a b c) :
    gaugeLift0 g v (.inl (a,b,c)) = ∑ i, ∑ j, ∑ k,
      Sp1.mat (pr 0 g) a i * Sp1.mat (pr 1 g) b j * Sp1.mat (pr 2 g) c k * v (.inl (i,j,k)) := by
  simp only [gaugeLift0_def, operator_apply, gaugeMatrix_apply, four, Fintype.sum_sum_type,
    tensor_ll, tensor_lr, zero_mul, Finset.sum_const_zero, add_zero, Fintype.sum_prod_type]

theorem gaugeLift0_inr (g : CoveringGaugeGroup) (v : Spinor) (a b d) :
    gaugeLift0 g v (.inr (a,b,d)) = ∑ i, ∑ j,
      Sp1.mat (pr 0 g) a i * square (Sp1.mat (pr 1 g)) b j * diagEntry (last g) d *
        v (.inr (i,j,d)) := by
  simp [-Fin.sum_univ_two, gaugeLift0_def, operator_apply, gaugeMatrix_apply, four,
    Fintype.sum_prod_type, mat_diag, Matrix.diagonal_apply]

@[simp] theorem norm_gaugeLift0 (g : CoveringGaugeGroup) (v : Spinor) :
    ‖gaugeLift0 g v‖ = ‖v‖ := by
  rw [norm_eq_sqrt_real_inner, real_inner_eq, inner_gaugeLift0, ← real_inner_eq,
    ← norm_eq_sqrt_real_inner]

/-! ## Smooth dependence on ambient coordinates -/

open scoped ContDiff

abbrev QuaternionTuple := ℍ × ℍ × ℍ × ℍ

@[expose] def embed (g : CoveringGaugeGroup) : QuaternionTuple :=
  (pr 0 g, pr 1 g, pr 2 g, Sp1.diag (last g))

def opL : (Weight → Weight → ℂ) →L[ℝ] Spinor →L[ℝ] Spinor :=
  LinearMap.toContinuousLinearMap {
    toFun A := operator (Matrix.of A)
    map_add' A B := map_add operator (Matrix.of A) (Matrix.of B)
    map_smul' c A := map_smul operator c (Matrix.of A)
  }

theorem opL_eq (A : Mat) : opL (fun i k => A i k) = operator A := by rfl

private def ambMat (x : QuaternionTuple) : Mat :=
  tensor (Sp1.qmat x.1) (Sp1.qmat x.2.1) (Sp1.qmat x.2.2.1)
    (square (Sp1.qmat x.2.1)) (Sp1.qmat x.2.2.2)

def ambient (x : QuaternionTuple) : Spinor →L[ℝ] Spinor := operator (ambMat x)

theorem ambient_embed (g : CoveringGaugeGroup) :
    ambient (embed g) = (gaugeLift0 g).toContinuousLinearMap := by rfl

def entry (i k : Fin 2) : ℍ →L[ℝ] ℂ :=
  LinearMap.toContinuousLinearMap {
    toFun x := Sp1.qmat x i k
    map_add' := by intros; simp
    map_smul' := by intros; simp
  }

theorem entry_eq (i k : Fin 2) (x : ℍ) : entry i k x = Sp1.qmat x i k := by rfl

private theorem smooth_square (i k : Fin 3) :
    ContDiff ℝ ∞ (fun x => square (Sp1.qmat x) i k) := by
  fin_cases i <;> fin_cases k <;> simp [square, ← entry_eq] <;> fun_prop

theorem smooth_ambient : ContDiff ℝ ∞ ambient := by
  change ContDiff ℝ ∞ (opL ∘ fun x i k => ambMat x i k)
  refine opL.contDiff.comp (contDiff_pi.mpr fun i => contDiff_pi.mpr fun k => ?_)
  cases i <;> cases k <;>
    simp only [ambMat, tensor_ll, tensor_lr, tensor_rl, tensor_rr, ← entry_eq]
  · fun_prop
  · exact contDiff_const
  · exact contDiff_const
  · refine ContDiff.mul (ContDiff.mul ?_ ?_) ?_
    · fun_prop
    · exact (smooth_square _ _).comp (by fun_prop)
    · fun_prop

theorem continuous_gaugeLift0_apply (v : Spinor) :
    Continuous (fun g => gaugeLift0 g v) := by
  have he : Continuous embed := by unfold embed; fun_prop
  have h := (smooth_ambient.continuous.comp he).clm_apply (continuous_const (y := v))
  simp only [Function.comp_apply, ambient_embed] at h
  exact h

end Yamabe.Monopole.Spinor

end

end OAI
