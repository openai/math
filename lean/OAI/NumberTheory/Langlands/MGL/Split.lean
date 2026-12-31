module

public import OAI.NumberTheory.Langlands.MGL.AdelicBasic
public import OAI.NumberTheory.Langlands.AdeleSplit

/-!
# Positive central splitting

Adelic UnitVol; determinant norm and splitting of its logarithm via archimedean scalars.
-/

@[expose] public section

noncomputable section

open Matrix Topology

namespace OAI.NumberTheory.Langlands.MGL

open Analysis.Langlands

variable {n : ℕ} {F : Type} [Field F] [NumberField F]

instance : UnitVol (Adele F) where
  uvol :=
    { toFun := fun x ↦ (Idele.modulus F x : ℝ)
      map_one' := by simp
      map_mul' := by simp }
  uvol_pos _ := Units.coe_nnreal_pos _
  continuous_uvol := NNReal.continuous_coe.comp (Units.continuous_val.comp (Idele.modulus F).continuous)

lemma uvol_idele (x : Idele F) : uvol x = (Idele.modulus F x : ℝ) := rfl

lemma detNorm_adele (g : MGL n (Adele F)) :
    detNorm g = (Idele.modulus F (GeneralLinearGroup.det g) : ℝ) := rfl

/-- Log norm of determinant. -/
def logDet : MGL n (Adele F) →* Multiplicative ℝ :=
  logEquiv.toMulEquiv.toMonoidHom.comp
    ((Idele.modulus F).toMonoidHom.comp GeneralLinearGroup.det)

lemma logDet_apply (g : MGL n (Adele F)) : logDet g = .ofAdd (Real.log (detNorm g)) := rfl

@[fun_prop]
lemma continuous_logDet : Continuous (logDet (n := n) (F := F)) :=
  logEquiv.continuous.comp ((Idele.modulus F).continuous.comp GeneralLinearGroup.continuous_det)

lemma logDet_eq_one {g : MGL n (Adele F)} : logDet g = 1 ↔ detNorm g = 1 := by
  rw [logDet_apply]
  change Real.log _ = 0 ↔ _
  rw [← Real.exp_injective.eq_iff, Real.exp_log (detNorm_pos g), Real.exp_zero]

variable (n F)

/-- Scalar used in splitting. -/
def splitUnit : Multiplicative ℝ →ₜ* Idele F :=
  (Idele.split F).comp ((rpowHom (n : ℝ)⁻¹).comp logEquiv.symm)

/-- Splitting by positive archimedean scalars. -/
def split : Multiplicative ℝ →* MGL n (Adele F) :=
  (scalar (Fin n)).comp (splitUnit n F).toMonoidHom

variable {n F}

@[fun_prop]
lemma continuous_split : Continuous (split n F) := by
  have h : Continuous (fun t ↦ (split n F t).val) :=
    (continuous_pi fun _ ↦ Units.continuous_val.comp (splitUnit n F).continuous).matrix_diagonal
  exact Units.continuous_iff.mpr ⟨h, by simp_rw [← map_inv]; exact h.comp continuous_inv⟩

lemma split_commute (t : Multiplicative ℝ) (g : MGL n (Adele F)) :
    Commute (split n F t) g :=
  GeneralLinearGroup.scalar_commute _ _

lemma detNorm_split [NeZero n] (t : Multiplicative ℝ) :
    detNorm (split n F t) = Real.exp t.toAdd := by
  rw [detNorm_adele]
  change (Idele.modulus F (GeneralLinearGroup.det
    (scalar (Fin n) (Idele.split F (rpowHom _ (logEquiv.symm t))))) : ℝ) = _
  rw [GeneralLinearGroup.det_scalar, Fintype.card_fin, map_pow, Idele.modulus_split,
    Units.val_pow_eq_pow_val, rpowHom_val, NNReal.rpow_inv_natCast_pow _ (NeZero.ne n),
    coe_logEquiv_symm_apply]

@[simp]
lemma logDet_split [NeZero n] (t : Multiplicative ℝ) : logDet (split n F t) = t := by
  rw [logDet_apply, detNorm_split, Real.log_exp]; rfl

lemma isClosedEmbedding_split [NeZero n] : IsClosedEmbedding (split n F) :=
  Function.LeftInverse.isClosedEmbedding logDet_split continuous_logDet continuous_split

/-- Center to determinant norm one. -/
def centered : MGL n (Adele F) →* MGL n (Adele F) where
  toFun g := split n F ((logDet g)⁻¹) * g
  map_one' := by simp
  map_mul' g h := by
    rw [map_mul, mul_inv, map_mul, mul_assoc, (split_commute _ g).left_comm, ← mul_assoc]

lemma centered_apply (g : MGL n (Adele F)) :
    centered g = split n F ((logDet g)⁻¹) * g := rfl

@[fun_prop]
lemma continuous_centered : Continuous (centered (n := n) (F := F)) :=
  (continuous_split.comp continuous_logDet.inv).mul continuous_id'

@[simp]
lemma centered_split (t : Multiplicative ℝ) : centered (split n F t) = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · exact Units.ext (Matrix.ext fun i ↦ i.elim0)
  · have : NeZero n := ⟨hn⟩
    simp [centered_apply]

@[simp]
lemma logDet_centered (g : MGL n (Adele F)) : logDet (centered g) = 1 := by
  rcases eq_or_ne n 0 with rfl | hn
  · have : g = 1 := Units.ext (Matrix.ext fun i ↦ i.elim0)
    simp [this]
  · have : NeZero n := ⟨hn⟩
    rw [centered_apply, map_mul, logDet_split, inv_mul_cancel]

@[simp]
lemma detNorm_centered (g : MGL n (Adele F)) : detNorm (centered g) = 1 :=
  logDet_eq_one.mp (logDet_centered g)

lemma centered_of_detNorm {g : MGL n (Adele F)} (h : detNorm g = 1) :
    centered g = g := by
  rw [centered_apply, logDet_eq_one.mpr h, inv_one, map_one, one_mul]

@[simp]
lemma split_mul_centered (g : MGL n (Adele F)) :
    split n F (logDet g) * centered g = g := by
  rw [centered_apply, map_inv, mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.MGL
