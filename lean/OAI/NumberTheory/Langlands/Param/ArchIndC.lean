module

public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.ParamInd

/-!
# Induction from the complex multiplicative group
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.Param

open LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsArch K]

private theorem coset_iff {u v : LocalWeil K} :
    (u : LocalWeil K ⧸ (ofComplex K).toMonoidHom.range) = v ↔
      toGalois K u = toGalois K v := by
  rw [QuotientGroup.eq]
  change _ ∈ Set.range (ofComplex K) ↔ _
  rw [← toGalois_eq_one_iff_arch, map_mul, map_inv, inv_mul_eq_one]

private def cover (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K] :
    Bool → LocalWeil K
  | false => 1
  | true => j K

private theorem cover_cosets (h : absDegree K = 1) :
    Function.Bijective (fun i =>
      (cover K i : LocalWeil K ⧸ (ofComplex K).toMonoidHom.range)) := by
  constructor
  · rintro (_|_) (_|_) e
    · rfl
    · exact False.elim (AbsGal.archConj_ne_one h (by simpa [cover] using (coset_iff.mp e).symm))
    · exact False.elim (AbsGal.archConj_ne_one h (by simpa [cover] using coset_iff.mp e))
    · rfl
  · intro x
    induction x using QuotientGroup.induction_on with
    | _ w =>
      induction w using arch_cases with
      | pos z => exact ⟨false, coset_iff.mpr (by simp [cover])⟩
      | neg _ z => exact ⟨true, coset_iff.mpr (by simp [cover])⟩

theorem index_ofComplex_real (h : absDegree K = 1) :
    (ofComplex K).toMonoidHom.range.index = 2 :=
  (Nat.card_congr (Equiv.ofBijective _ (cover_cosets h)).symm).trans (by simp)

theorem index_ofComplex_complex (h : absDegree K = 2) :
    (ofComplex K).toMonoidHom.range.index = 1 := by
  rw [show (ofComplex K).toMonoidHom.range = ⊤ from
    MonoidHom.range_eq_top.mpr (surjective_ofComplex h), Subgroup.index_top]

variable (K) in
theorem goodInd_ofComplex : GoodInd (ofComplex K) := by
  refine ⟨isOpenEmbedding_ofComplex K, Subgroup.finiteIndex_iff.mpr ?_⟩
  rcases absDegree_arch K with h | h
  · rw [index_ofComplex_real h]; decide
  · rw [index_ofComplex_complex h]; decide

/-- Complex conjugation. -/
def starHom : ℂˣ →ₜ* ℂˣ where
  toFun := star
  map_one' := star_one _
  map_mul' z w := (star_mul z w).trans (mul_comm _ _)
  continuous_toFun := continuous_star

@[simp] theorem starHom_apply (z) : starHom z = star z := rfl

variable (P : Param ℂˣ)

theorem comp_ind_ofComplex_real (h : absDegree K = 1) :
    (P.ind (ofComplex K)).comp (ofComplex K) = P + P.comp starHom := by
  let a : Bool → ℂˣ →ₜ* ℂˣ := fun i => cond i starHom (.id _)
  rw [ind_split P (goodInd_ofComplex K) a (cover K) (cover_cosets h)]
  · simp [a, add_comm]
  · rintro (_|_) z
    · simp [cover, a]
    · simp [cover, a, j_mul_ofComplex h]

theorem comp_ind_ofComplex_complex (h : absDegree K = 2) :
    (P.ind (ofComplex K)).comp (ofComplex K) = P :=
  comp_ind_of_surjective P (goodInd_ofComplex K) (surjective_ofComplex h)

theorem char_ind_ofComplex_neg (h : absDegree K = 1) (z : ℂˣ) :
    (P.ind (ofComplex K)).char (ofComplex K z * j K) = 0 := by
  apply char_ind_zero P (goodInd_ofComplex K)
  intro i
  induction i using QuotientGroup.induction_on with
  | _ w =>
    intro e
    have e' : toGalois K (ofComplex K z * j K * w) = toGalois K w := coset_iff.mp e
    exact AbsGal.archConj_ne_one h (by simpa using e')

end OAI.NumberTheory.Langlands.Param
