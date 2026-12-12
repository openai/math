module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.Flag
public import Mathlib.Analysis.Complex.Polynomial.Basic
import OAI.NumberTheory.Transcendence.MumfordTate.M.RHRows
import OAI.NumberTheory.Transcendence.Fields.Automorphism

/-!
# Arranging columns

If the span of columns descends, obtain a normalized column set. And at ℚ:
given a flag defined over ℚ, put it in standard form by an integral change of basis.
Based on the MumfordTate.M.RH arguments (Upper, Flag); recycling also for the RH part.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
open Matrix MumfordTate.M

variable {m n : Type*} [DecidableEq m] [Fintype m] [DecidableEq n] [Fintype n]

variable {K : Type*} [Field K]

omit [DecidableEq n] in
lemma minor (Y : Matrix n m K) (L : Matrix m n K) (hL : L * Y = 1) :
    ∃ f : m → n, IsUnit (Y.submatrix f id) := by
  have e := RH.det_mul_rect L Y
  rw [hL, det_one] at e
  by_contra! hh
  refine one_ne_zero (e.trans (Finset.sum_eq_zero fun i _ => ?_))
  exact mul_eq_zero_of_right _ (not_not.mp fun hn =>
    hh i ((isUnit_iff_isUnit_det _).mpr (Ne.isUnit hn)))

omit [DecidableEq n] [DecidableEq m] [Fintype n] [Fintype m] in
lemma fixed_mat (s : K →+* ℂ) (Y : Matrix n m ℂ)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (s x) = s x) → Y.map σ.toRingHom = Y) :
    ∃ Z : Matrix n m K, Z.map s = Y := by
  let := s.toAlgebra
  have : CharZero K := s.charZero
  have hh (i j) : ∃ z, s z = Y i j :=
    (Fields.fixed_iff K (Y i j)).mp fun σ =>
      congrArg (fun A => A i j) (h σ.toRingEquiv σ.commutes)
  choose Z hZ using hh
  exact ⟨of Z, Matrix.ext hZ⟩

omit [DecidableEq n] in
lemma descend_columns (s : K →+* ℂ) (Y : Matrix n m ℂ)
    (L : Matrix m n ℂ) (hL : L * Y = 1)
    (h : ∀ σ : ℂ ≃+* ℂ, (∀ x, σ (s x) = s x) →
      ∃ D, Y.map σ.toRingHom = Y * D) :
    ∃ (U : GL m ℂ) (f : m → n) (Z : Matrix n m K),
      Y * U⁻¹.val = Z.map s ∧ (Z.map s).submatrix f id = 1 := by
  obtain ⟨f,U,eU⟩ := minor Y L hL
  let W := Y * U⁻¹.val
  have hw : W * U.val = Y := by unfold W; rw [Matrix.mul_assoc,Units.inv_mul,Matrix.mul_one]
  have h1 : W.submatrix f id = 1 := by
    change Y.submatrix f id * U⁻¹.val = _
    rw [← eU, Units.mul_inv]
  have fixed (σ : ℂ ≃+* ℂ) (e : ∀ x, σ (s x) = s x) : W.map σ.toRingHom = W := by
    obtain ⟨D,hD⟩ := h σ e
    let X := U.val * D * (U⁻¹.val.map σ.toRingHom)
    have hx : W.map σ.toRingHom = W * X := by
      unfold X W
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, hw, Matrix.map_mul, hD]
    have hx' : (W.submatrix f id).map σ.toRingHom = (W.submatrix f id) * X :=
      congrArg (fun A => A.submatrix f id) hx
    rw [h1, Matrix.map_one _ (map_zero _) (map_one _),Matrix.one_mul] at hx'
    rw [hx,← hx', Matrix.mul_one]

  obtain ⟨Z,hZ⟩ := fixed_mat s W fixed
  exact ⟨U,f,Z,hZ.symm,hZ.symm ▸ h1⟩

lemma clear_rows_left (Y : Matrix (m ⊕ n) m ℚ) :
    ∃ G : GL (m ⊕ n) ℤ,
      (G.val.map (algebraMap ℤ ℚ) * Y).submatrix Sum.inr id = 0 := by
  obtain ⟨d,h⟩ := IsLocalization.exist_integer_multiples_of_finite (nonZeroDivisors ℤ)
    (Function.uncurry Y)
  choose Z hZ using h
  let Z' := of fun i j => Z (i,j)
  let D : ℚ := (d:ℤ)
  have hZ' : Z'.map (algebraMap ℤ ℚ) = D • Y :=
    Matrix.ext fun i j => (hZ (i,j)).trans (zsmul_eq_mul ..)
  have ne : D ≠ 0 := Int.cast_ne_zero.mpr (nonZeroDivisors.ne_zero d.property)
  obtain ⟨G,hG⟩ := RH.exists_rows Z'
  refine ⟨G, ?_⟩
  rw [← smul_eq_zero_iff_right ne]
  have e := congrArg (fun x => x.map (algebraMap ℤ ℚ)) hG
  change ((G.val * Z').map (algebraMap ℤ ℚ)).submatrix Sum.inr id = _ at e
  rw [Matrix.map_mul, hZ', Matrix.mul_smul,Matrix.map_zero _ (map_zero _)] at e
  exact e

lemma clear_rows_right (Y : Matrix (m ⊕ n) n ℚ) :
    ∃ G : GL (m ⊕ n) ℤ,
      (G.val.map (algebraMap ℤ ℚ) * Y).submatrix Sum.inl id = 0 := by
  let e := Equiv.sumComm n m
  obtain ⟨G,hG⟩ := clear_rows_left (Y.submatrix e id)
  refine ⟨Units.map (Matrix.reindexRingEquiv ℤ e).toRingHom.toMonoidHom G, ?_⟩
  rw [Matrix.submatrix_mul _ _ _ e _ e.bijective]
  change (G.val.map (algebraMap ℤ ℚ)).submatrix Sum.inr (e.symm ∘ e) * Y.submatrix e id = 0
  rw [Equiv.symm_comp_self]
  exact hG

abbrev glZ : GL m ℤ →* GL m ℂ := GeneralLinearGroup.map (algebraMap ℤ ℂ)
abbrev glGal (σ : ℂ ≃+* ℂ) : GL m ℂ →* GL m ℂ := GeneralLinearGroup.map σ.toRingHom

lemma glGal_z (σ : ℂ ≃+* ℂ) (G : GL m ℤ) : glGal σ (glZ G) = glZ G :=
  Units.ext (Matrix.ext fun i j => DFunLike.congr_fun
    (Subsingleton.elim (σ.toRingHom.comp (algebraMap ℤ ℂ)) (algebraMap ℤ ℂ)) (G.val i j))

lemma arrange {r : Type*} (g : r → n) (Y : Matrix n m ℂ)
    (L : Matrix m n ℂ) (hL : L * Y = 1)
    (h : ∀ σ : ℂ ≃+* ℂ, ∃ D, Y.map σ.toRingHom = Y * D)
    (clear : ∀ Z : Matrix n m ℚ, ∃ G : GL n ℤ,
      (G.val.map (algebraMap ℤ ℚ) * Z).submatrix g id = 0) :
    ∃ G : GL n ℤ, ((glZ G).val * Y).submatrix g id = 0 := by
  obtain ⟨U,_,Z,e,-⟩ := descend_columns (algebraMap ℚ ℂ) Y L hL (fun σ _ => h σ)
  obtain ⟨G,hG⟩ := clear Z
  have eq : (glZ G).val = (G.val.map (algebraMap ℤ ℚ)).map (algebraMap ℚ ℂ) :=
    Matrix.ext fun i j => DFunLike.congr_fun (Subsingleton.elim (algebraMap ℤ ℂ)
      ((algebraMap ℚ ℂ).comp (algebraMap ℤ ℚ))) (G.val i j)
  have h0 : (((glZ G).val * Y) * U⁻¹.val).submatrix g id = 0 := by
    rw [Matrix.mul_assoc,e,eq,← Matrix.map_mul]
    change ((G.val.map (algebraMap ℤ ℚ) * Z).submatrix g id).map (algebraMap ℚ ℂ) = _
    rw [hG,Matrix.map_zero _ (map_zero _)]
  change ((glZ G).val * Y).submatrix g id * U⁻¹.val = 0 at h0
  refine ⟨G, ?_⟩
  rw [← Matrix.mul_one (Matrix.submatrix _ _ _), ← Units.inv_mul U, ← Matrix.mul_assoc,h0,Matrix.zero_mul]

lemma arrange_left (M : GL (m ⊕ n) ℂ)
    (h : ∀ σ, (M⁻¹ * glGal σ M).val.toBlocks₂₁ = 0) :
    ∃ G : GL (m ⊕ n) ℤ, (glZ G * M).val.toBlocks₂₁ = 0 := by
  let Y := M.val.submatrix id Sum.inl
  have e : (M⁻¹.val.submatrix Sum.inl id) * Y = 1 := by
    change (M⁻¹.val * M.val).submatrix Sum.inl Sum.inl = _
    rw [Units.inv_mul]
    ext i j; simp [one_apply]
  apply arrange Sum.inr Y _ e _ clear_rows_left
  intro σ
  let Q := M⁻¹ * glGal σ M
  refine ⟨Q.val.toBlocks₁₁, ?_⟩
  change (glGal σ M).val.submatrix id Sum.inl = _
  rw [show glGal σ M = M * Q from (mul_inv_cancel_left ..).symm,Units.val_mul]
  ext i j
  simp only [mul_apply,submatrix_apply,id_eq,Fintype.sum_sum_type]
  have hz (k) : Q.val (.inr k) (.inl j) = 0 :=
    congrArg (fun A => A k j) (h σ)
  simp only [hz,mul_zero,Finset.sum_const_zero,add_zero]
  rfl

lemma arrange_right (M : GL (m ⊕ n) ℂ)
    (h : ∀ σ, (M⁻¹ * glGal σ M).val.toBlocks₁₂ = 0) :
    ∃ G : GL (m ⊕ n) ℤ, (glZ G * M).val.toBlocks₁₂ = 0 := by
  let Y := M.val.submatrix id Sum.inr
  have e : (M⁻¹.val.submatrix Sum.inr id) * Y = 1 := by
    change (M⁻¹.val * M.val).submatrix Sum.inr Sum.inr = _
    rw [Units.inv_mul]
    ext i j; simp [one_apply]
  apply arrange Sum.inl Y _ e _ clear_rows_right
  intro σ
  let Q := M⁻¹ * glGal σ M
  refine ⟨Q.val.toBlocks₂₂, ?_⟩
  change (glGal σ M).val.submatrix id Sum.inr = _
  rw [show glGal σ M = M * Q from (mul_inv_cancel_left ..).symm,Units.val_mul]
  ext i j
  simp only [mul_apply,submatrix_apply,id_eq,Fintype.sum_sum_type]
  have hz (k) : Q.val (.inl k) (.inr j) = 0 :=
    congrArg (fun A => A k j) (h σ)
  simp only [hz,mul_zero,Finset.sum_const_zero,zero_add]
  rfl

open Groups

lemma arrange_flag {U F T : Type} [DecidableEq U] [Fintype U] [DecidableEq F] [Fintype F]
    [DecidableEq T] [Fintype T] (M : GL (U ⊕ F ⊕ T) ℂ)
    (h : ∀ σ, IsFlag (M⁻¹ * glGal σ M).val) :
    ∃ G : GL (U ⊕ F ⊕ T) ℤ, IsFlag (glZ G * M).val := by
  obtain ⟨G,hG⟩ := arrange_left M (fun σ => (h σ).u)
  let N := glZ G * M
  let Q := upperGL₂₂ N hG
  have h' (σ) : (Q⁻¹ * glGal σ Q).val.toBlocks₁₂ = 0 := by
    have e : (Q⁻¹ * glGal σ Q).val = (N⁻¹ * glGal σ N).val.toBlocks₂₂ := by
      symm; exact toBlocks₂₂_mul_upper (B := (glGal σ N).val) (toBlocks₂₁_units_inv hG)
    rw [e, show N = glZ G * M from rfl,map_mul,glGal_z,_root_.mul_inv_rev,_root_.mul_assoc,
      inv_mul_cancel_left]
    exact (h σ).t
  obtain ⟨H,hH⟩ := arrange_right Q h'
  refine ⟨glSum (1,H) * G, ?_⟩
  rw [map_mul,_root_.mul_assoc]
  change IsFlag (GeneralLinearGroup.map _ (glSum (1,H)) * N).val
  rw [map_glSum,map_one,Units.val_mul, glSum_val]
  exact ⟨toBlocks₂₁_mul_zero rfl hG, by rw [toBlocks₂₂_mul_upper rfl]; exact hH⟩

lemma arrange_flag_right {U F T : Type} [DecidableEq U] [Fintype U] [DecidableEq F]
    [Fintype F] [DecidableEq T] [Fintype T] (M : GL (U ⊕ F ⊕ T) ℂ)
    (h : ∀ σ, IsFlag (M * (glGal σ M)⁻¹).val) :
    ∃ G : GL (U ⊕ F ⊕ T) ℤ, IsFlag (M * glZ G).val := by
  obtain ⟨G,hG⟩ := arrange_flag M⁻¹ (fun σ => by rw [map_inv,inv_inv]; exact h σ)
  refine ⟨G⁻¹, ?_⟩
  have := hG.gl_inv
  rw [_root_.mul_inv_rev, inv_inv, ← map_inv] at this
  exact this

end OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Detector
