module

public import OAI.Probability.Langlands.Cov.Invariance

/-!
# Products of covariances
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open scoped Matrix Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius

variable {ι κ : Type*}

namespace Herm

/-- Block sum. -/
def prod (A : Herm ι) (B : Herm κ) : Herm (ι ⊕ κ) :=
  mk (Matrix.fromBlocks A.val 0 0 B.val)
    (by simp [Matrix.IsHermitian, Matrix.fromBlocks_conjTranspose])

@[simp] theorem val_prod (A : Herm ι) (B : Herm κ) :
    (A.prod B).val = Matrix.fromBlocks A.val 0 0 B.val := rfl

theorem smul_prod (A : Herm ι) (B : Herm κ) (r : ℝ) :
    r • A.prod B = (r • A).prod (r • B) :=
  Herm.ext <| by simp [Matrix.fromBlocks_smul]

theorem add_prod (A A' : Herm ι) (B B' : Herm κ) :
    A.prod B + A'.prod B' = (A + A').prod (B + B') :=
  Herm.ext <| by simp [Matrix.fromBlocks_add]

@[simp]
theorem inner_prod [Fintype ι] [Fintype κ]
    (A A' : Herm ι) (B B' : Herm κ) :
    inner ℝ (A.prod B) (A'.prod B') = inner ℝ A A' + inner ℝ B B' := by
  simp [inner_eq_trace, Matrix.trace, Matrix.fromBlocks_multiply, Fintype.sum_sum_type]

@[simp]
theorem norm_prod_sq [Fintype ι] [Fintype κ] (A : Herm ι) (B : Herm κ) :
    ‖A.prod B‖ ^ 2 = ‖A‖ ^ 2 + ‖B‖ ^ 2 := by simp only [← real_inner_self_eq_norm_sq, inner_prod]

end Herm

namespace Cov

variable [Fintype ι] [Fintype κ]

section
variable [DecidableEq ι] [DecidableEq κ]

theorem exp_block (A : Matrix ι ι ℂ) (B : Matrix κ κ ℂ) :
    NormedSpace.exp (Matrix.fromBlocks A 0 0 B) =
    Matrix.fromBlocks (NormedSpace.exp A) 0 0 (NormedSpace.exp B) := by
  let f : Matrix ι ι ℂ × Matrix κ κ ℂ →+* Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ := {
    toFun x := Matrix.fromBlocks x.1 0 0 x.2
    map_one' := Matrix.fromBlocks_one
    map_zero' := Matrix.fromBlocks_zero
    map_mul' := by simp [Matrix.fromBlocks_multiply]
    map_add' := by simp [Matrix.fromBlocks_add] }
  have cf : Continuous f := by
    change Continuous fun x : Matrix ι ι ℂ × Matrix κ κ ℂ ↦ Matrix.fromBlocks x.1 0 0 x.2
    fun_prop
  have hp : NormedSpace.exp (A,B) = (NormedSpace.exp A, NormedSpace.exp B) :=
    Prod.ext (NormedSpace.map_exp (RingHom.fst ..) continuous_fst _)
      (NormedSpace.map_exp (RingHom.snd ..) continuous_snd _)
  exact (NormedSpace.map_exp f cf (A,B)).symm.trans (congrArg f hp)

theorem val_exp_prod (A : Herm ι) (B : Herm κ) :
    (exp (A.prod B)).val = Matrix.fromBlocks (exp A).val 0 0 (exp B).val := by
  simp [val_exp, Matrix.fromBlocks_smul, exp_block]

end

/-- Product (independent blocks). -/
def Point.prod (P : Point ι) (Q : Point κ) : Point (ι ⊕ κ) :=
  ⟨Matrix.fromBlocks P.val 0 0 Q.val, by
    classical
    simpa [val_exp_prod] using (exp ((log P).prod (log Q))).posDef⟩

variable (P P' : Point ι) (Q Q' : Point κ)

@[simp]
theorem Point.val_prod : (P.prod Q).val = Matrix.fromBlocks P.val 0 0 Q.val := rfl

variable [DecidableEq ι] [DecidableEq κ]

@[simp]
theorem exp_prod (A : Herm ι) (B : Herm κ) : exp (A.prod B) = (exp A).prod (exp B) :=
  Point.ext (val_exp_prod ..)

@[simp]
theorem log_prod : log (P.prod Q) = (log P).prod (log Q) := by
  simpa using log_exp ((log P).prod (log Q))

@[simp]
theorem pow_prod (s : ℝ) : pow (P.prod Q) s = (pow P s).prod (pow Q s) := by
  simp [pow, Herm.smul_prod]

@[simp]
theorem root_prod : root (P.prod Q) = (root P).prod (root Q) :=
  pow_prod ..

variable (F : Frame ι) (G : Frame κ)

/-- Product of frames. -/
def Frame.prod : Frame (ι ⊕ κ) where
  val := Matrix.fromBlocks F 0 0 G
  inv := Matrix.fromBlocks (F⁻¹ : Frame ι) 0 0 (G⁻¹ : Frame κ)
  val_inv := by
    rw [Matrix.fromBlocks_multiply, Units.mul_inv, Units.mul_inv]
    simp
  inv_val := by
    rw [Matrix.fromBlocks_multiply, Units.inv_mul, Units.inv_mul]
    simp

@[simp]
theorem Frame.coe_prod :
    (F.prod G : Matrix (ι ⊕ κ) (ι ⊕ κ) ℂ) =
      Matrix.fromBlocks (F : Matrix ι ι ℂ) 0 0 (G : Matrix κ κ ℂ) := rfl

@[simp]
theorem Frame.inv_prod : (F.prod G)⁻¹ = F⁻¹.prod G⁻¹ := rfl

@[simp]
theorem prod_smul_prod : F.prod G • (P.prod Q) = (F • P).prod (G • Q) :=
  Point.ext <| by simp [Matrix.fromBlocks_multiply, Matrix.fromBlocks_conjTranspose]

@[simp]
theorem Point.frame_prod : (P.prod Q).frame = P.frame.prod Q.frame :=
  Units.ext (by simp)

@[simp]
theorem dist_prod_sq :
    dist (P.prod Q) (P'.prod Q') ^ 2 = dist P P' ^ 2 + dist Q Q' ^ 2 := by
  simp [dist_eq]

@[simp]
theorem line_prod (s : ℝ) :
    line (P.prod Q) (P'.prod Q') s = (line P P' s).prod (line Q Q' s) := by
  simp [line]

end Cov
end OAI.Probability.Langlands
