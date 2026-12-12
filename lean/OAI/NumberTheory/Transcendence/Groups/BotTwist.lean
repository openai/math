module

public import Mathlib.FieldTheory.IntermediateField.Adjoin.Defs
public import OAI.NumberTheory.Transcendence.Groups.Affine.Twist
public import OAI.NumberTheory.Transcendence.Groups.Group.Defs

/-!
# Field of definition over a bottom intermediate field

Also wrappers for the twist API in multiplicative notation.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.Groups

variable {K : Type} [Field K] [Algebra K ℂ]
variable {X Y : Type} [HasSigma X] [HasSigma Y]

@[simp] lemma fixes_bot_iff {σ : GalC} :
    Fixes σ (⊥ : IntermediateField K ℂ) ↔ Fixes σ K := by
  refine ⟨fun h => h.of_tower K, fun h => h.of_range_subset ?_⟩
  rintro _ ⟨x, rfl⟩
  exact x.prop

lemma Fixes.bot (σ : GalC) : Fixes σ (⊥ : IntermediateField ℚ ℂ) :=
  fixes_bot_iff.mpr (.rat _)

lemma isRationalPoint_bot {x : X} :
    IsRationalPoint (⊥ : IntermediateField K ℂ) x ↔ IsRationalPoint K x := by
  simp only [IsRationalPoint, fixes_bot_iff]

lemma definedOver_bot {s : Set X} :
    DefinedOver (⊥ : IntermediateField K ℂ) s ↔ DefinedOver K s := by
  simp only [DefinedOver, fixes_bot_iff]

lemma equivariantOver_bot {f : X → Y} :
    EquivariantOver (⊥ : IntermediateField K ℂ) f ↔ EquivariantOver K f := by
  simp only [EquivariantOver, fixes_bot_iff]

lemma rationalOn_bot_field {s : Set X} {f : s → Y} :
    RationalOn (⊥ : IntermediateField K ℂ) f ↔ RationalOn K f := by
  simp only [RationalOn, fixes_bot_iff]

lemma zSubgroupClosureOver_bot [Group X] [Preaffine X] (s : Set X) :
    zSubgroupClosureOver (⊥ : IntermediateField K ℂ) s = zSubgroupClosureOver K s := by
  simp only [zSubgroupClosureOver, definedOver_bot]

variable {σ τ : GalC}

variable (K) in
lemma Fixes.one : Fixes 1 K := .refl _

lemma Fixes.mul (h : Fixes σ K) (h' : Fixes τ K) : Fixes (σ * τ) K := h'.trans h

lemma Fixes.inv (h : Fixes σ K) : Fixes σ⁻¹ K := h.symm

lemma Fixes.pow (h : Fixes σ K) (n : ℕ) : Fixes (σ ^ n) K := by
  induction n with
  | zero => rw [pow_zero]; exact .one _
  | succ _ ih => rw [pow_succ]; exact ih.mul h

lemma one_twist (x : X) : twist 1 x = x := twist_refl _

lemma mul_twist (σ τ : GalC) (x : X) :
    twist (σ * τ) x = twist σ (twist τ x) := twist_trans ..

lemma inv_twist_twist (σ : GalC) (x : X) :
    twist σ⁻¹ (twist σ x) = x := twist_symm_twist ..

lemma twist_inv_twist (σ : GalC) (x : X) :
    twist σ (twist σ⁻¹ x) = x := twist_twist_symm ..

lemma pow_twist_of_fixed {x : X} (h : twist σ x = x) (n : ℕ) :
    twist (σ ^ n) x = x := by
  induction n with
  | zero => rw [pow_zero, one_twist]
  | succ _ ih => rw [pow_succ, mul_twist, h, ih]

end OAI.NumberTheory.Transcendence.Groups
