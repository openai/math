module

public import OAI.NumberTheory.Langlands.LocalWeil.Class

import OAI.NumberTheory.Langlands.LocalWeil.Presentation

/-!
# Local Weil class at infinity
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [harch : IsArch K]

theorem ClassCriterion.of_arch (p : LocalWeil K →ₜ* Kˣ)
    (hc : absDegree K = 2 → ∀ z, archEmb K (p (ofComplex K z)) = (z : ℂ)⁻¹)
    (hr : absDegree K = 1 → ∀ z, archEmb K (p (ofComplex K z)) = (Complex.normSq z : ℂ)⁻¹)
    (hj : absDegree K = 1 → p (j K) = -1) :
    ClassCriterion K p where
  ord _ := (not_isArch K harch).elim
  norm _ _ _ _ := (not_isArch K harch).elim
  complex := hc
  real := hr
  conj := hj

private theorem complex_exists (h : absDegree K = 2) : ∃ p, ClassCriterion K p := by
  let f := Units.map (archEmbEquiv h).symm.toRingHom.toMonoidHom
  have cf : Continuous f :=
    Continuous.units_map _ (isometry_archEmbEquiv_symm h).continuous
  let p : LocalWeil K →ₜ* Kˣ :=
    ⟨f.comp (complexEquiv h).toMonoidHom, cf.comp (complexEquiv h).continuous⟩
  refine ⟨p⁻¹, .of_arch _ (fun _ z => ?_) (by omega) (by omega)⟩
  change archEmb K ((f (complexEquiv h (ofComplex K z)))⁻¹ : Kˣ) = _
  rw [complexEquiv_ofComplex, Units.val_inv_eq_inv_val, map_inv₀]
  exact congrArg Inv.inv ((archEmbEquiv h).apply_symm_apply z)

private theorem real_exists (h : absDegree K = 1) : ∃ p, ClassCriterion K p := by
  let f := Units.map ((realHom K).toMonoidHom.comp Complex.normSq.toMonoidHom)
  have cf : Continuous f :=
    Continuous.units_map _ ((isometry_realHom K).continuous.comp Complex.continuous_normSq)
  have sq : (-1) ^ 2 = f (-1) := Units.ext (by simp [f])
  have bar (z) : -1 * f z = f (star z) * -1 := by
    have : f (star z) = f z := Units.ext (by simp [f])
    rw [this, mul_comm]
  obtain ⟨p, hp, hj⟩ := exists_archLift K f (-1) (fun _ => sq) (fun _ => bar) (by omega)
  have cp : Continuous p := (continuous_arch_iff p).mpr (by simpa only [hp] using cf)
  refine ⟨⟨p⁻¹, cp.inv⟩, .of_arch _ (by omega) (fun _ z => ?_) (fun _ => ?_)⟩
  · change archEmb K ((p (ofComplex K z))⁻¹ : Kˣ) = _
    rw [hp, Units.val_inv_eq_inv_val, map_inv₀]
    exact congrArg Inv.inv (archEmb_realHom K _)
  · change (p (j K))⁻¹ = _
    rw [hj]
    simp

theorem classCriterion_classArith_arch (K : Type) [NontriviallyNormedField K] [LocalFld K]
    [IsArch K] : ClassCriterion K (classArith K) := by
  apply classCriterion_classArith_of_exists
  rcases absDegree_arch K with h | h
  · exact real_exists h
  · exact complex_exists h

theorem archEmb_classArith_complex (h : absDegree K = 2) (z : ℂˣ) :
    archEmb K (classArith K (ofComplex K z)) = (z : ℂ)⁻¹ :=
  (classCriterion_classArith_arch K).complex h z

theorem archEmb_classArith_real (h : absDegree K = 1) (z : ℂˣ) :
    archEmb K (classArith K (ofComplex K z)) = (Complex.normSq z : ℂ)⁻¹ :=
  (classCriterion_classArith_arch K).real h z

theorem classArith_j (h : absDegree K = 1) : classArith K (j K) = -1 :=
  (classCriterion_classArith_arch K).conj h

theorem archEmb_classGeom_complex (h : absDegree K = 2) (z : ℂˣ) :
    archEmb K (classGeom K (ofComplex K z)) = z := by
  rw [classGeom_apply, Units.val_inv_eq_inv_val, map_inv₀, archEmb_classArith_complex h, inv_inv]

theorem archEmb_classGeom_real (h : absDegree K = 1) (z : ℂˣ) :
    archEmb K (classGeom K (ofComplex K z)) = Complex.normSq z := by
  rw [classGeom_apply, Units.val_inv_eq_inv_val, map_inv₀, archEmb_classArith_real h, inv_inv]

theorem classGeom_j (h : absDegree K = 1) : classGeom K (j K) = -1 := by
  rw [classGeom_apply, classArith_j h]
  simp

theorem val_classGeom_real (h : absDegree K = 1) (z : ℂˣ) :
    (classGeom K (ofComplex K z) : K) = realHom K (Complex.normSq z) :=
  (archEmb K).injective (by rw [archEmb_classGeom_real h, archEmb_realHom])

theorem ClassCriterion.eq_arch {p : LocalWeil K →ₜ* Kˣ} (hp : ClassCriterion K p) :
    p = classArith K := by
  have eq (z) : p (ofComplex K z) = classArith K (ofComplex K z) := by
    apply Units.ext
    apply (archEmb K).injective
    rcases absDegree_arch K with h | h
    · rw [hp.real h, archEmb_classArith_real h]
    · rw [hp.complex h, archEmb_classArith_complex h]
  ext w : 1
  induction w using arch_cases with
  | pos z => exact eq z
  | neg h z => rw [map_mul, map_mul, hp.conj h, classArith_j h, eq]

end OAI.NumberTheory.Langlands.LocalWeil
