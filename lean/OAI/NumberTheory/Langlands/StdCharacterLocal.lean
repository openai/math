module

public import OAI.NumberTheory.Langlands.StdCharacter
public import OAI.NumberTheory.Langlands.RingHom.RingNorm
public import OAI.NumberTheory.Langlands.AddCharacter.Scale
public import OAI.NumberTheory.Langlands.PadicFractionalPart
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import OAI.NumberTheory.Langlands.LocalFieldReal
import OAI.NumberTheory.Langlands.PadicLocalField
import OAI.NumberTheory.Langlands.RingHom.Continuous
import OAI.NumberTheory.Langlands.LocalNorm
import Mathlib.RingTheory.Trace.Basic

/-!
# Standard additive character of local fields: formulas and functoriality
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Analysis.Langlands Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]
  {L : Type} [NontriviallyNormedField L] [LocalFld L]

theorem stdCharacter_isStd : IsStdCharacter (stdCharacter K) := by
  apply isStdCharacter_stdCharacter_of_exists
  rcases LocalFld.dichotomy K with h | h
  · refine ⟨AddCharacter.mk (fun x => Real.fourierChar ((realHom K).algebraTrace x))
      (by simp [AddChar.map_add_eq_mul]) (Real.continuous_fourierChar.comp
        (RingHom.continuous_algebraTrace (isometry_realHom K))), ?_, ?_⟩
    · intro _ _ x
      rw [AddCharacter.mk_apply, ← RingHom.algebraTrace_algebraMap, algebraMap_real]
    · intro p _ _ _
      have := ((algebraMap ℚ_[p] K).ultra_iff (isometry_algebraMap _ _).continuous).mp
        inferInstance
      exact (not_isArch K h).elim
  · refine ⟨AddCharacter.mk (fun x =>
      AddCircle.toCircle (-pfrac _ ((padicHom K (norm_resChar K)).algebraTrace x)))
      (by intros; rw [map_add, map_add, neg_add, AddCircle.toCircle_add])
      (AddCircle.continuous_toCircle.comp (((continuous_pfrac _).comp
        (RingHom.continuous_algebraTrace (isometry_padicHom K _))).neg)), ?_, ?_⟩
    · intro _ _
      have := ((algebraMap ℝ K).isArch_iff (isometry_algebraMap _ _).continuous).mp
        inferInstance
      exact (not_isArch K this).elim
    · intro p hp _ _ x n z hz
      have he : resChar K = ⟨p, hp.out⟩ := by
        erw [resChar_eq_iff]
        change ‖(p : K)‖ < 1
        rw [← map_natCast (algebraMap ℚ_[p] K), norm_algebraMap'', Padic.norm_p]
        exact inv_lt_one_of_one_lt₀ (by exact_mod_cast hp.out.one_lt)
      have hp' := congrArg Subtype.val he
      dsimp at hp'
      subst p
      rw [AddCharacter.mk_apply, ← algebraMap_padic, RingHom.algebraTrace_algebraMap,
        pfrac_eq _ _ _ hz, ← AddCircle.coe_neg, AddCircle.toCircle_apply_mk,
        div_one, Real.fourierChar_apply']

variable {K}

theorem stdCharacter_arch [Algebra ℝ K] [NormSMulClass ℝ K] (x : K) :
    stdCharacter K x = Real.fourierChar (Algebra.trace ℝ K x) :=
  (stdCharacter_isStd K).arch x

omit [LocalFld K] in
theorem IsStdCharacter.pfrac {ψ : AddCharacter K} (h : IsStdCharacter ψ)
    (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K] [NormSMulClass ℚ_[p] K] (x : K) :
    ψ x = AddCircle.toCircle (-pfrac p (Algebra.trace ℚ_[p] K x)) := by
  obtain ⟨z, n, hz⟩ := exists_pfrac_repr (Algebra.trace ℚ_[p] K x)
  rw [h.padic _ _ _ _ hz, pfrac_eq _ _ _ hz, ← AddCircle.coe_neg,
    AddCircle.toCircle_apply_mk, div_one, Real.fourierChar_apply']

theorem stdCharacter_pfrac (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K]
    [NormSMulClass ℚ_[p] K] (x : K) :
    stdCharacter K x = AddCircle.toCircle (-pfrac p (Algebra.trace ℚ_[p] K x)) :=
  (stdCharacter_isStd K).pfrac p x

theorem stdCharacter_eq_one_iff (p : ℕ) [Fact p.Prime] [Algebra ℚ_[p] K]
    [NormSMulClass ℚ_[p] K] (x : K) :
    stdCharacter K x = 1 ↔ ‖Algebra.trace ℚ_[p] K x‖ ≤ 1 := by
  rw [stdCharacter_pfrac p, ← @AddCircle.toCircle_zero 1,
    (AddCircle.injective_toCircle one_ne_zero).eq_iff, neg_eq_zero, pfrac_eq_zero]

theorem stdCharacter_eq_one_of_norm_le [IsUltrametricDist K] {x : K}
    (hx : ‖x‖ ≤ 1) : stdCharacter K x = 1 :=
  letI := resAlgebra K
  (stdCharacter_eq_one_iff (resChar K).val x).mpr ((norm_trace_le _ x).trans hx)

theorem IsStdCharacter.unique {ψ φ : AddCharacter K}
    (h : IsStdCharacter ψ) (h' : IsStdCharacter φ) : ψ = φ := by
  ext x : 1
  rcases LocalFld.dichotomy K with ha | hu
  · let := archAlgebra K
    rw [h.arch, h'.arch]
  · let := resAlgebra K
    rw [h.pfrac (resChar K).val, h'.pfrac (resChar K).val]

theorem stdCharacter_real (x : ℝ) : stdCharacter ℝ x = Real.fourierChar x := by
  rw [stdCharacter_arch, Algebra.trace_self, LinearMap.id_apply]

variable (K)

theorem stdCharacter_ne_one : stdCharacter K ≠ 1 := by
  intro h
  rcases LocalFld.dichotomy K with ha | hu
  · let := archAlgebra K
    have := LocalFld.finiteDimensional ℝ K
    apply Real.fourierChar_ne_one
    ext y : 1
    obtain ⟨x, rfl⟩ := Algebra.trace_surjective ℝ K y
    rw [← stdCharacter_arch, h]
    rfl
  · let := resAlgebra K
    have := LocalFld.finiteDimensional ℚ_[(resChar K).val] K
    obtain ⟨y, hy⟩ := NontriviallyNormedField.non_trivial (α := ℚ_[(resChar K).val])
    obtain ⟨x, rfl⟩ := Algebra.trace_surjective _ K y
    refine hy.not_ge ((stdCharacter_eq_one_iff _ _).mp ?_)
    simp [h]

theorem stdCharacter_algebra_trace [Algebra K L] [NormSMulClass K L] (x : L) :
    stdCharacter K (Algebra.trace K L x) = stdCharacter L x := by
  have := LocalFld.finiteDimensional K L
  rcases LocalFld.dichotomy K with ha | hu
  · let := archAlgebra K
    have := LocalFld.finiteDimensional ℝ K
    let := normedAlgebraOfIsometry ((algebraMap K L).comp (algebraMap ℝ K))
      ((isometry_algebraMap _ _).comp (isometry_algebraMap _ _))
    have : IsScalarTower ℝ K L := IsScalarTower.of_algebraMap_eq' rfl
    rw [stdCharacter_arch, Algebra.trace_trace, stdCharacter_arch]
  · let := resAlgebra K
    have := LocalFld.finiteDimensional ℚ_[(resChar K).val] K
    let := normedAlgebraOfIsometry
      ((algebraMap K L).comp (algebraMap ℚ_[(resChar K).val] K))
      ((isometry_algebraMap _ _).comp (isometry_algebraMap _ _))
    have : IsScalarTower ℚ_[(resChar K).val] K L := IsScalarTower.of_algebraMap_eq' rfl
    rw [stdCharacter_pfrac (resChar K).val, Algebra.trace_trace,
      stdCharacter_pfrac (resChar K).val]

variable {K}

theorem stdCharacter_trace {f : K →+* L} (hf : Continuous f) (x : L) :
    stdCharacter K (f.algebraTrace x) = stdCharacter L x :=
  letI := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  stdCharacter_algebra_trace K x

theorem stdCharacter_of_surjective {f : K →+* L} (hf : Continuous f)
    (hs : Function.Surjective f) (x : K) :
    stdCharacter L (f x) = stdCharacter K x := by
  let := normedAlgebraOfIsometry f (f.isometry_of_continuous_local hf)
  change stdCharacter L (algebraMap K L x) = _
  have : Module.finrank K L = 1 :=
    Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr ⟨f.injective, hs⟩
  rw [← stdCharacter_algebra_trace K, Algebra.trace_algebraMap, this, one_smul]

theorem stdCharacter_iso {e : K ≃+* L} (he : Continuous e) (x : K) :
    stdCharacter L (e x) = stdCharacter K x :=
  stdCharacter_of_surjective (f := e.toRingHom) he e.surjective x

end OAI.NumberTheory.Langlands
