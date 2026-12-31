module

public import OAI.NumberTheory.Langlands.LocalFieldArch
public import Mathlib.Analysis.RCLike.Basic

/-!
# Archimedean fields as `RCLike`

An optional `RCLike` structure to reuse mathlib analysis. Use `letI := archRCLike K`,
or `letI := archRCLikeOfAlgebra K` to start with an existing normed algebra structure.
Suitable for abstract archimedean fields; do not mix with existing RCLike instances.
-/

public section

noncomputable section

open scoped ComplexConjugate ComplexOrder

namespace OAI.NumberTheory.Langlands

variable (K : Type) [NontriviallyNormedField K] [LocalFld K] [IsArch K]


private lemma exists_star (x : K) : ∃ y, archEmb K y = conj (archEmb K x) := by
  rcases absDegree_arch K with h | h
  · obtain ⟨r, rfl⟩ := surjective_realHom h x
    exact ⟨realHom K r, by simp⟩
  · exact surjective_archEmb h _

/-- Conjugation in a local archimedean field. -/
def archStar (x : K) : K := (exists_star K x).choose

@[simp] lemma archEmb_archStar (x : K) : archEmb K (archStar K x) = conj (archEmb K x) :=
  (exists_star K x).choose_spec

/-- `I` in a local archimedean field (zero if real). -/
def archI : K :=
  if h : absDegree K = 2 then (archEmbEquiv h).symm Complex.I else 0

lemma archEmb_archI :
    archEmb K (archI K) = if absDegree K = 2 then Complex.I else 0 := by
  unfold archI
  split
  · exact (archEmbEquiv _).apply_symm_apply _
  · exact map_zero _

/-- Optional instance preserving a given real normed algebra structure. -/
abbrev archRCLikeOfAlgebra [NormedAlgebra ℝ K] : RCLike K where
  toNormedField := inferInstance
  lt_norm_lt x y hx h := by
    obtain ⟨r, hr, hr'⟩ := exists_between h
    have : ‖realHom K r‖ = r := by
      rw [← norm_archEmb]
      simp [abs_of_pos (hx.trans_lt hr)]
    exact ⟨_, this.symm ▸ hr, by rwa [this]⟩
  toNormedAlgebra := inferInstance
  toCompleteSpace := inferInstance
  star := archStar K
  star_involutive x := by
    apply (archEmb K).injective
    simp
  star_mul x y := by
    change archStar K (x*y) = archStar K y * archStar K x
    apply (archEmb K).injective
    simp [mul_comm]
  star_add x y := by
    change archStar K (x+y) = archStar K x + archStar K y
    apply (archEmb K).injective
    simp
  toDecidableEq := Classical.typeDecidableEq K
  toPartialOrder := PartialOrder.lift _ (archEmb K).injective
  re := Complex.reAddGroupHom.comp (archEmb K).toAddMonoidHom
  im := Complex.imAddGroupHom.comp (archEmb K).toAddMonoidHom
  I := archI K
  I_re_ax := by simp [archEmb_archI, apply_ite]
  I_mul_I_ax := by
    by_cases h : absDegree K = 2
    · right
      apply (archEmb K).injective
      simp [archEmb_archI, h]
    · left
      apply (archEmb K).injective
      simp [archEmb_archI, h]
  ofReal_re_ax r := by simp [algebraMap_real]
  ofReal_im_ax r := by simp [algebraMap_real]
  re_add_im_ax z := by
    apply (archEmb K).injective
    rcases absDegree_arch K with h | h
    · obtain ⟨r, rfl⟩ := surjective_realHom h z
      simp [algebraMap_real]
    · simp [algebraMap_real, archEmb_archI, h]
  mul_re_ax x y := by simp
  mul_im_ax x y := by simp
  conj_re_ax x := by
    change (archEmb K (archStar K x)).re = (archEmb K x).re
    simp
  conj_im_ax x := by
    change (archEmb K (archStar K x)).im = -(archEmb K x).im
    simp
  conj_I_ax := by
    change archStar K (archI K) = -archI K
    apply (archEmb K).injective
    simp [archEmb_archI, apply_ite]
  norm_sq_eq_def_ax z := by
    rw [← norm_archEmb, Complex.sq_norm]
    exact Complex.normSq_apply _
  mul_im_I_ax z := by
    rcases absDegree_arch K with h | h
    · obtain ⟨r, rfl⟩ := surjective_realHom h z
      simp
    · simp [archEmb_archI, h]
  le_iff_re_im := Iff.rfl

/-- Optional instance using `archAlgebra`. -/
abbrev archRCLike : RCLike K :=
  letI := archAlgebra K
  archRCLikeOfAlgebra K

end OAI.NumberTheory.Langlands
