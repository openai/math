module

public import OAI.Probability.Langlands.Cov.Chart

/-!
# Reindexing in covariance geometry
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands

open scoped Matrix

variable {ι κ μ : Type*}

namespace Herm

open NumberTheory.Langlands

def reindex (H : Herm ι) (e : ι ≃ κ) : Herm κ :=
  .mk _ (H.isHermitian.submatrix e.symm)

@[simp] theorem val_reindex (H : Herm ι) (e : ι ≃ κ) :
    (H.reindex e).val = Matrix.reindex e e H.val := rfl

theorem reindex_add (H K : Herm ι) (e : ι ≃ κ) :
    (H+K).reindex e = H.reindex e + K.reindex e := rfl

theorem reindex_smul (H : Herm ι) (e : ι ≃ κ) (t : ℝ) :
    (t • H).reindex e = t • H.reindex e := rfl

@[simp] theorem reindex_refl (H : Herm ι) :
    H.reindex (.refl _) = H := rfl

theorem reindex_reindex (H : Herm ι) (e : ι ≃ κ) (f : κ ≃ μ) :
    (H.reindex e).reindex f = H.reindex (e.trans f) := rfl

variable [Fintype ι] [Fintype κ]

open scoped Matrix.Norms.Frobenius in
theorem inner_reindex (H K : Herm ι) (e : ι ≃ κ) :
    inner ℝ (H.reindex e) (K.reindex e) = inner ℝ H K := by
  change inner ℝ (H.reindex e).val _ = inner ℝ H.val _
  rw [Matrix.inner_eq_sum,Matrix.inner_eq_sum]
  exact Fintype.sum_equiv e.symm _ _ fun _ => Fintype.sum_equiv e.symm _ _ fun _ => rfl

theorem norm_reindex (H : Herm ι) (e : ι ≃ κ) :
    ‖H.reindex e‖ = ‖H‖ := by
  rw [←Real.sqrt_sq (norm_nonneg (H.reindex e)), ←real_inner_self_eq_norm_sq]
  rw [inner_reindex,real_inner_self_eq_norm_sq,Real.sqrt_sq (norm_nonneg _)]

def reindexIso (e : ι ≃ κ) : Herm ι ≃ₗᵢ[ℝ] Herm κ where
  toFun H := H.reindex e
  invFun K := K.reindex e.symm
  left_inv _ := by simp [reindex_reindex]
  right_inv _ := by simp [reindex_reindex]
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := norm_reindex ..

@[simp] theorem reindexIso_apply (e : ι ≃ κ) (H : Herm ι) :
    reindexIso e H = H.reindex e := rfl

end Herm

namespace Cov

@[simp] theorem Point.reindex_refl (P : Point ι) :
    P.reindex (.refl _) = P := rfl

theorem Point.reindex_reindex (P : Point ι) (e : ι ≃ κ) (f : κ ≃ μ) :
    (P.reindex e).reindex f = P.reindex (e.trans f) := rfl

@[simp] theorem Point.reindex_symm (P : Point ι) (e : ι ≃ κ) :
    (P.reindex e).reindex e.symm = P := by simp [Point.reindex_reindex]

@[simp] theorem Point.reindex_symm' (P : Point ι) (e : κ ≃ ι) :
    (P.reindex e.symm).reindex e = P := by simp [Point.reindex_reindex]

@[fun_prop] theorem Point.continuous_reindex (e : ι ≃ κ) :
    Continuous (Point.reindex · e) := by
  apply Point.isEmbedding_val.continuous_iff.mpr
  change Continuous (fun P : Point ι => P.val.submatrix e.symm e.symm)
  fun_prop

variable [DecidableEq ι] [DecidableEq κ]

theorem Point.reindex_one (e : ι ≃ κ) :
    (1 : Point ι).reindex e = 1 := by
  ext
  simp [Matrix.one_apply]

theorem reindex_diag (s : ι → ℝ) (e : ι ≃ κ) :
    (diag s).reindex e = diag (s ∘ e.symm) := by
  ext; simp [Matrix.diagonal_apply]

variable [Fintype ι] [Fintype κ]

def Frame.reindex (e : ι ≃ κ) : Frame ι ≃* Frame κ :=
  Units.mapEquiv (Matrix.reindexAlgEquiv ℝ ℂ e).toMulEquiv

@[simp] theorem Frame.val_reindex (F : Frame ι) (e : ι ≃ κ) :
    (Frame.reindex e F : Matrix κ κ ℂ) = Matrix.reindex e e ↑F := rfl

theorem Point.reindex_inv (P : Point ι) (e : ι ≃ κ) :
    P⁻¹.reindex e = (P.reindex e)⁻¹ :=
  Point.ext (Matrix.inv_reindex _ _ _).symm

theorem Point.reindex_smul (P : Point ι) (e : ι ≃ κ) (F : Frame ι) :
    (F • P).reindex e = Frame.reindex e F • P.reindex e := by
  apply Point.ext
  rw [val_reindex,val_smul,val_smul,val_reindex,Frame.val_reindex]
  let g := Matrix.reindexAlgEquiv ℝ ℂ e
  let A : Matrix ι ι ℂ := F
  change g (A * P.val * Aᴴ) = g A * g P.val * g Aᴴ
  rw [map_mul, map_mul]

open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius in
theorem reindex_exp (H : Herm ι) (e : ι ≃ κ) :
    (exp H).reindex e = exp (H.reindex e) :=
  Point.ext (NormedSpace.map_exp (Matrix.reindexAlgEquiv ℝ ℂ e)
    ((Matrix.reindexAlgEquiv ℝ ℂ e).toLinearEquiv.toLinearMap.continuous_of_finiteDimensional)
    ((2 : ℝ) • H.val))

theorem reindex_log (P : Point ι) (e : ι ≃ κ) :
    (log P).reindex e = log (P.reindex e) := by
  rw [←exp_log P, reindex_exp,log_exp,log_exp]

theorem reindex_pow (P : Point ι) (e : ι ≃ κ) (t : ℝ) :
    (pow P t).reindex e = pow (P.reindex e) t := by
  rw [pow, reindex_exp,Herm.reindex_smul,reindex_log,pow]

theorem reindex_root (P : Point ι) (e : ι ≃ κ) :
    (root P).reindex e = root (P.reindex e) :=
  reindex_pow ..

theorem reindex_frame (P : Point ι) (e : ι ≃ κ) :
    Frame.reindex e P.frame = (P.reindex e).frame :=
  Units.ext (congrArg Point.val (reindex_root P e))

theorem reindex_line (P Q : Point ι) (e : ι ≃ κ) (t : ℝ) :
    (line P Q t).reindex e = line (P.reindex e) (Q.reindex e) t := by
  simp only [line,Point.reindex_smul,reindex_pow,map_inv,reindex_frame]

theorem reindex_mid (P Q : Point ι) (e : ι ≃ κ) :
    (mid P Q).reindex e = mid (P.reindex e) (Q.reindex e) :=
  reindex_line ..

theorem dist_reindex (P Q : Point ι) (e : ι ≃ κ) :
    dist (P.reindex e) (Q.reindex e) = dist P Q := by
  rw [dist_eq,←reindex_frame,←map_inv,←Point.reindex_smul,←reindex_log,Herm.norm_reindex,
    dist_eq]

end Cov
end OAI.Probability.Langlands
