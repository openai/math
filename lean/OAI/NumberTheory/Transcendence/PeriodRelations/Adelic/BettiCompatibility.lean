module

public import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.GenericPeriods

/-!
# Agreement on Betti structures

Basic lemmas.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic

open Matrix Groups

namespace SameBetti

local notation "ι" => algebraMap ℚ ℂ

variable {n m : Type} [DecidableEq n] [Fintype n] [DecidableEq m] [Fintype m]
    {P P' P'' : GL n ℂ} {Q Q' : GL m ℂ}

lemma refl (P : GL n ℂ) : SameBetti P P := ⟨1, by simp⟩

lemma symm (h : SameBetti P P') : SameBetti P' P := by
  obtain ⟨R, rfl⟩ := h
  exact ⟨R⁻¹, by rw [map_inv, mul_inv_cancel_right]⟩

lemma trans (h : SameBetti P P') (h' : SameBetti P' P'') : SameBetti P P'' := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨T, rfl⟩ := h'
  exact ⟨R * T, by rw [map_mul, _root_.mul_assoc]⟩

lemma map (h : SameBetti P P') (σ : ℂ →+* ℂ) :
    SameBetti (GeneralLinearGroup.map σ P) (GeneralLinearGroup.map σ P') := by
  obtain ⟨R, rfl⟩ := h
  refine ⟨R, ?_⟩
  rw [_root_.map_mul]
  congr 1
  ext i j
  exact RingHom.congr_fun (Subsingleton.elim (σ.comp ι) ι) _

lemma mul_left (h : SameBetti P P') (A : GL n ℂ) : SameBetti (A * P) (A * P') := by
  obtain ⟨R, rfl⟩ := h
  exact ⟨R, (_root_.mul_assoc ..).symm⟩

lemma sum (h : SameBetti P P') (g : SameBetti Q Q') :
    SameBetti (glSum (P, Q)) (glSum (P', Q')) := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨T, rfl⟩ := g
  exact ⟨glSum (R, T), by rw [map_glSum, ← _root_.map_mul]; rfl⟩

lemma tens (h : SameBetti P P') (g : SameBetti Q Q') :
    SameBetti (glTens (P, Q)) (glTens (P', Q')) := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨T, rfl⟩ := g
  exact ⟨glTens (R, T), by rw [map_glTens, ← _root_.map_mul]; rfl⟩

lemma dual (h : SameBetti P P') : SameBetti (glDual P) (glDual P') := by
  obtain ⟨R, rfl⟩ := h
  exact ⟨glDual R, by rw [map_glDual, _root_.map_mul]⟩

lemma exists_matrix (h : SameBetti P P') :
    ∃ R : Matrix n n ℚ, P'.val = P.val * R.map ι := by
  obtain ⟨R, rfl⟩ := h
  exact ⟨R.val, rfl⟩

lemma of_matrix (R : Matrix n n ℚ) (e : P'.val = P.val * R.map ι) : SameBetti P P' := by
  have he : R.map ι = (P⁻¹).val * P'.val := by rw [e, ← Matrix.mul_assoc]; simp
  have hd : IsUnit (ι R.det) := by
    rw [RingHom.map_det]
    exact (Matrix.isUnit_iff_isUnit_det _).mp (show IsUnit (R.map ι) from
      he.symm ▸ (P⁻¹).isUnit.mul P'.isUnit)
  have hr : IsUnit R := by
    rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
    exact fun hn => hd.ne_zero (by rw [hn, map_zero])
  exact ⟨hr.unit, Units.ext e⟩

lemma quotient (h : SameBetti P P') {f : Matrix m n ℂ} {R R' : Matrix m n ℚ}
    (hR : f * P.val = Q.val * R.map ι) (hR' : f * P'.val = Q'.val * R'.map ι)
    (hs : Function.Surjective R'.mulVec) :
    SameBetti Q Q' := by
  obtain ⟨A, e⟩ := h.exists_matrix
  obtain ⟨B, hb⟩ := mulVec_surjective_iff_exists_right_inverse.mp hs
  apply of_matrix (R * A * B)
  rw [Matrix.map_mul, ← Matrix.mul_assoc, Matrix.map_mul, ← Matrix.mul_assoc, ← hR,
    Matrix.mul_assoc f, ← e, hR', Matrix.mul_assoc, ← Matrix.map_mul, hb]
  simp

end SameBetti

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic
