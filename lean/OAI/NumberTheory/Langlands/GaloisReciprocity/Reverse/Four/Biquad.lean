module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four
public import OAI.NumberTheory.Langlands.GaloisBasic
public import Mathlib.NumberTheory.NumberField.Basic
import OAI.NumberTheory.Langlands.ImaginaryQuadratic
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Biquadratic extensions

To instantiate the four-group example over any number field.
-/

public section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four

open IntermediateField

variable {F : Type} [Field F] [NumberField F]


private theorem root_outside (E : IntermediateField F (AlgClosure F))
    [FiniteDimensional F E] :
    ∃ x : AlgClosure F, x ∉ E ∧ ∀ g : AbsGal F, g x = x ∨ g x = -x := by
  let E' := E.restrictScalars ℚ
  have : FiniteDimensional ℚ E' := FiniteDimensional.trans ℚ F E
  obtain ⟨M, _, _, _, d, r, hr, _, x, hx⟩ :=
    exists_split_imaginary_quadratic_many ∅ Set.finite_empty E'
  have h : x.val ^ 2 = -r := by simpa using congrArg M.val hx
  refine ⟨x.val, ?_, fun g => sq_eq_sq_iff_eq_or_eq_neg.mp ?_⟩
  · intro z
    have i : x.val ∈ E' ⊓ M := ⟨z, x.property⟩
    rw [d.inf_eq_bot] at i
    obtain ⟨q, e⟩ := mem_bot.mp i
    have : q ^ 2 = -r := by
      apply (algebraMap ℚ (AlgClosure F)).injective
      rwa [map_pow, e, map_neg, map_natCast]
    have b : (0 : ℚ) < r := by exact_mod_cast hr.pos
    exact ((neg_neg_of_pos b).trans_le (sq_nonneg q)).ne' this
  · rw [← map_pow, h, map_neg, map_natCast]

private theorem fresh_sign (E : IntermediateField F (AlgClosure F))
    [FiniteDimensional F E] :
    ∃ (c : AbsGal F →* ℤˣ) (D : IntermediateField F (AlgClosure F)),
      Continuous c ∧ FiniteDimensional F D ∧
      (∀ g ∈ D.fixingSubgroup, c g = 1) ∧
      ∀ z, ∃ g ∈ E.fixingSubgroup, c g = z := by
  classical
  obtain ⟨x, outside, h⟩ := root_outside E
  have ne : -x ≠ x :=
    neg_ne_self.mpr (fun e => outside (by rw [e]; exact E.zero_mem))
  let c : AbsGal F →* ℤˣ := {
    toFun g := if g x = x then 1 else -1
    map_one' := ite_eq_left rfl
    map_mul' g t := by
      change (if g (t x) = x then _ else _) = _
      rcases h t with a|a <;> rcases h g with b|b <;> simp [a, b, ne] }
  let D := F⟮x⟯
  have : FiniteDimensional F D := adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)
  have ker (g) (hg : g ∈ D.fixingSubgroup) : c g = 1 :=
    ite_eq_left ((D.mem_fixingSubgroup_iff g).mp hg x (mem_adjoin_simple_self F x))
  refine ⟨c, D, ?_, this, ker, ?_⟩
  · apply continuous_of_continuousAt_one
    rw [ContinuousAt, map_one]
    exact tendsto_const_nhds.congr' (Filter.eventuallyEq_of_mem
      (D.fixingSubgroup_isOpen.mem_nhds D.fixingSubgroup.one_mem)
      (fun g hg => (ker g hg).symm))
  · intro z
    obtain rfl|rfl := Int.units_eq_one_or z
    · exact ⟨1, E.fixingSubgroup.one_mem, map_one _⟩
    · rw [← InfiniteGalois.fixedField_fixingSubgroup E, mem_fixedField_iff] at outside
      push Not at outside
      obtain ⟨g, hg, moves⟩ := outside
      exact ⟨g, hg, ite_eq_right moves⟩

variable (F)

/-- A biquadratic extension, specified as a continuous quotient. -/
theorem biquad : ∃ p : AbsGal F →* Klein, Continuous p ∧ Function.Surjective p := by
  obtain ⟨c, D, cc, fin, ker, hs⟩ := fresh_sign (F := F) ⊥
  obtain ⟨d, _, cd, _, _, fresh⟩ := fresh_sign D
  refine ⟨c.prod d, cc.prodMk cd, ?_⟩
  rintro ⟨x, y⟩
  obtain ⟨g, _, rfl⟩ := hs x
  obtain ⟨t, ht, e⟩ := fresh ((d g)⁻¹ * y)
  refine ⟨g * t, Prod.ext ?_ ?_⟩
  · change c _ = c g
    rw [map_mul, ker t ht, mul_one]
  · change d _ = y
    rw [map_mul, e, mul_inv_cancel_left]

end OAI.NumberTheory.Langlands.GaloisReciprocity.Reverse.Four
