module

public import OAI.NumberTheory.Transcendence.MixedTate.Modular.PureLinear
import OAI.NumberTheory.Transcendence.Groups.Affine.Twist

/-!
# Endomorphism detection on modular homology

Given the matrix-diagonality input, we detect morphisms of systems between
objects presented via the period lattice, with μ-model dR rationality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MixedTate.Modular

open Groups Matrix
open Function (Injective Surjective)

lemma factorVec {m n : Type} [Fintype n] {X : Type*} [AddCommGroup X] [Module ℂ X]
    (f : X →ₗ[ℂ] n → ℂ) (g : X →ₗ[ℂ] m → ℂ)
    (hf : Surjective f) (hk : ∀ x, f x = 0 → g x = 0) :
    ∃ A : Matrix m n ℂ, ∀ x, A *ᵥ f x = g x := by
  classical
  obtain ⟨r, hr⟩ := f.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hf)
  refine ⟨LinearMap.toMatrix' (g ∘ₗ r), fun x => ?_⟩
  rw [LinearMap.toMatrix'_mulVec, LinearMap.comp_apply, ← sub_eq_zero, ← map_sub]
  exact hk _ (by rw [map_sub, ← LinearMap.comp_apply, hr, LinearMap.id_apply, sub_self])

namespace PureWitness

variable {O O' : Orbit} {m : ℕ}
variable {V : RSys ⊥ HT O.Ax} {V' : RSys ⊥ HT O'.Ax}
variable (W : PureWitness O m V) (W' : PureWitness O' m V')

variable {F : Matrix O'.Ax O.Ax ℂ}

lemma holMatrix (hF : V.IsHom V' F) :
    ∃ A : Matrix O' O ℂ, A * W.test = W'.test * F := by
  have sub (x : O.Ax → ℂ) (hx : W.test *ᵥ x = 0) :
      (W'.test * F) *ᵥ x = 0 := by
    rw [← mulVec_mulVec]
    have eig : (V.T distinguish).val *ᵥ x =
        hodgeChar (holType m).swap distinguish • x :=
      W.detect (by rw [W.test_T, mulVec_smul, hx, smul_zero, smul_zero])
        (by rw [W.antiTest_T, mulVec_smul])
    have h := W'.test_T distinguish (F *ᵥ x)
    rw [mulVec_mulVec x, ← hF.comm, ← mulVec_mulVec, eig, mulVec_smul, mulVec_smul] at h
    by_contra hn
    exact hol_ne (smul_left_injective ℂ hn h.symm)
  obtain ⟨A, hA⟩ := factorVec W.test.mulVecLin (W'.test * F).mulVecLin W.test_surjective sub
  exact ⟨A, Matrix.mulVec_injective (funext fun x => (mulVec_mulVec ..).symm.trans (hA x))⟩

variable {W W'} {A : Matrix O' O ℂ}

lemma holMatrix_lattice (hF : V.IsHom V' F) (e : A * W.test = W'.test * F)
    (x : O → ℂ) (hx : x ∈ O.lattice) :
    A *ᵥ x ∈ O'.lattice := by
  obtain ⟨y, hy, rfl⟩ := W.lattice_iff.mp hx
  rw [mulVec_mulVec, e, ← mulVec_mulVec]
  refine W'.test_mem (fun σ hσ => ?_)
  rw [twist_matrix_mulVec, hF.rat σ hσ, hy σ hσ]

lemma holMatrix_dR (e : A * W.test = W'.test * F) :
    A * W.dR = W'.dR * (V.dR V' F) := by
  simp only [dR, RSys.dR, Matrix.mul_smul, Matrix.smul_mul, ← Matrix.mul_assoc]
  rw [e, Matrix.mul_assoc W'.test (V'.P⁻¹).val, Units.inv_mul, Matrix.mul_one]

lemma dR_surjective (W : PureWitness O m V) : Surjective W.dR.mulVec := by
  intro x
  obtain ⟨y, hy⟩ := W.test_surjective ((tau ^ (m+1))⁻¹ • x)
  refine ⟨V.P.val *ᵥ y, ?_⟩
  rw [dR, smul_mulVec, ← mulVec_mulVec, mulVec_mulVec y, Units.inv_mul, one_mulVec,
    hy, smul_inv_smul₀ (pow_ne_zero _ tau_ne_zero)]

lemma MuModel.twist_dR (h : W.MuModel) (σ : Gal(ℂ/ℚ)) :
    twist σ.toRingEquiv W.dR = W.dR.submatrix (O.gal σ) id :=
  Matrix.ext (h σ)

private lemma fixes_bot (σ : GalC) : Fixes σ (⊥ : IntermediateField ℚ ℂ) := by
  rintro ⟨x, q, rfl⟩
  exact Fixes.rat σ q

lemma holMatrix_gal (h : W.MuModel) (h' : W'.MuModel)
    (hF : V.IsHom V' F) (e : A * W.test = W'.test * F)
    (σ : Gal(ℂ/ℚ)) (f : O') (g : O) :
    σ (A f g) = A (O'.gal σ f) (O.gal σ g) := by
  have eq : twist σ.toRingEquiv A = A.submatrix (O'.gal σ) (O.gal σ) := by
    refine Matrix.mulVec_injective (funext fun x => ?_)
    obtain ⟨x, rfl⟩ := twist_surjective σ.toRingEquiv x
    obtain ⟨y, rfl⟩ := W.dR_surjective x
    rw [twist_matrix_mulVec, mulVec_mulVec, mulVec_mulVec]
    congr 1
    rw [← twist_matrix_mul, h.twist_dR, submatrix_mul_equiv, holMatrix_dR e,
      twist_matrix_mul, hF.rat_dR _ (fixes_bot _), h'.twist_dR]
    rfl
  exact congrArg (fun z => z f g) eq

lemma hom_ext {G : Matrix O'.Ax O.Ax ℂ} (hF : IsRationalPoint ℚ F)
    (hG : IsRationalPoint ℚ G) (h : W'.test * F = W'.test * G) : F = G := by
  refine Matrix.ext_of_mulVec_single fun i => ?_
  have r : IsRationalPoint ℚ (Pi.single i 1 : O.Ax → ℂ) := by
    rw [isRationalPoint_pi_iff]
    intro j
    by_cases e : j = i <;> simp [e]
  apply W'.detect_rat
  · intro σ hσ; rw [twist_matrix_mulVec, hF σ hσ, r σ hσ]
  · intro σ hσ; rw [twist_matrix_mulVec, hG σ hσ, r σ hσ]
  · rw [mulVec_mulVec, mulVec_mulVec, h]

lemma holMatrix_diag [NoMix] (h : W.MuModel) (h' : W'.MuModel)
    (hF : V.IsHom V' F) (e : A * W.test = W'.test * F) (f : O') (g : O) :
    f.val ≠ g.val → A f g = 0 :=
  NoMix.diag W'.isQForm W'.diagOK W.isQForm W.diagOK A
    (holMatrix_gal h h' hF e) (holMatrix_lattice hF e) f g

lemma hom_zero [NoMix] (h : W.MuModel) (h' : W'.MuModel) (hne : O ≠ O')
    (hF : V.IsHom V' F) : F = 0 := by
  obtain ⟨A, e⟩ := W.holMatrix W' hF
  have z : A = 0 := by
    refine Matrix.ext fun f g => holMatrix_diag h h' hF e f g fun hfg => hne ?_
    exact g.property.symm.trans ((congrArg Newform.orbit hfg.symm).trans f.property)
  apply hom_ext (W' := W') hF.rat isRationalPoint_zero
  rw [← e, z, Matrix.zero_mul, Matrix.mul_zero]

lemma test_mul_coeff (W : PureWitness O m V) (a : O → ℂ) :
    W.test * W.coeff a = diagonal a * W.test := by
  refine Matrix.mulVec_injective (funext fun x => ?_)
  rw [← mulVec_mulVec, ← mulVec_mulVec, W.test_coeff]
  exact funext fun f => (mulVec_diagonal ..).symm

lemma end_eq_coeff [NoMix] (h : W.MuModel) {F : Matrix O.Ax O.Ax ℂ}
    (hF : V.IsHom V F) : ∃ a, O.Equivariant a ∧ F = W.coeff a := by
  obtain ⟨A, e⟩ := W.holMatrix W hF
  let a (f : O) := A f f
  have ha : O.Equivariant a := fun σ f => holMatrix_gal h h hF e σ f f
  refine ⟨a, ha, hom_ext (W' := W) hF.rat (W.coeff_rat ha) ?_⟩
  rw [← e, W.test_mul_coeff]
  congr 1
  refine Matrix.ext fun f g => ?_
  by_cases hfg : f = g
  · rw [hfg, diagonal_apply_eq]
  · rw [diagonal_apply_ne _ hfg]
    exact holMatrix_diag h h hF e f g (Orbit.val_injective.ne hfg)

lemma end_isUnit [NoMix] [GaloisTheory] (h : W.MuModel) {F : Matrix O.Ax O.Ax ℂ}
    (hF : V.IsHom V F) (hne : F ≠ 0) : IsUnit F := by
  obtain ⟨a, ha, rfl⟩ := end_eq_coeff h hF
  refine ⟨W.coeffGL a ?_, rfl⟩
  intro f hf
  have z : a = (fun _ => 0) := by
    funext g
    obtain ⟨σ, rfl⟩ := O.transitive f g
    rw [← ha, hf, map_zero]
  apply hne
  refine hom_ext (W' := W) hF.rat isRationalPoint_zero ?_
  rw [W.test_mul_coeff, z, diagonal_zero, Matrix.zero_mul, Matrix.mul_zero]

end PureWitness
end OAI.NumberTheory.Transcendence.MixedTate.Modular
