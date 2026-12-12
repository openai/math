module

public import OAI.NumberTheory.Transcendence.Groups.RationalPoint
public import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
public import OAI.NumberTheory.Transcendence.Groups.MatrixField
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Matrix field API for ℂ

Tools for rationality, twisting along subfield embeddings, Zariski closures.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix

variable {K : Type} [Field K] [Algebra K ℂ]
variable {n m : Type} [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
variable {p q : GL n ℂ} {F : IntermediateField K ℂ}

theorem matrixField_le_iff_rational : matrixField K p ≤ F ↔ IsRationalPoint F p := by
  rw [matrixField_le_iff_mem_range, isRationalPoint_gl_iff_range]
  rfl

variable (K) in
theorem isRationalPoint_matrixField (p : GL n ℂ) : IsRationalPoint (matrixField K p) p :=
  matrixField_le_iff_rational.mp le_rfl

theorem IsRationalPoint.matrixField_eq (h : IsRationalPoint K (p * q⁻¹)) :
    matrixField K p = matrixField K q := by
  apply eq_of_forall_ge_iff
  intro F
  rw [matrixField_le_iff_rational, matrixField_le_iff_rational]
  constructor
  · intro hp
    simpa using (h.mono F).inv.mul hp
  · intro hq
    simpa using (h.mono F).mul hq

variable {s : Set (GL n ℂ)}

theorem RationalOn.matrixField_le {f : s → GL m ℂ} (hf : RationalOn K f) (x : s) :
    matrixField K (f x) ≤ matrixField K x.val :=
  matrixField_le_iff_rational.mpr ((hf.mono _).isRationalPoint (isRationalPoint_matrixField K _))

theorem RationalOn.mem_matrixField {f : s → ℂ} (hf : RationalOn K f) (x : s) :
    f x ∈ matrixField K x.val :=
  isRationalPoint_iff_mem.mp ((hf.mono _).isRationalPoint (isRationalPoint_matrixField K _))

theorem RationalOn.unit_mem_matrixField {f : s → ℂˣ} (hf : RationalOn K f) (x : s) :
    (f x : ℂ) ∈ matrixField K x.val :=
  isRationalPoint_iff_mem.mp (isRationalPoint_units_iff.mp
    ((hf.mono _).isRationalPoint (isRationalPoint_matrixField K _)))

variable (ι : ℂ →ₐ[K] ℂ)

theorem exists_twist_gl_matrixField (p : GL n ℂ) :
    ∃ σ : GalC, Fixes σ K ∧ twist σ p = GeneralLinearGroup.map ι.toRingHom p ∧
      Set.EqOn σ ι (matrixField K p) := by
  obtain ⟨σ, h⟩ := Fields.exists_extend_adjoin (Set.finite_range _)
    (ι.comp (matrixField K p).val)
  exact ⟨_, fixes_algEquiv σ,
    Units.ext (Matrix.ext fun i j => h ⟨_, matrixField_mem K p i j⟩),
    fun _ hx => h ⟨_, hx⟩⟩

theorem exists_twist_gl (p : GL n ℂ) :
    ∃ σ : GalC, Fixes σ K ∧ twist σ p = GeneralLinearGroup.map ι.toRingHom p := by
  obtain ⟨σ, h₁, h₂, -⟩ := exists_twist_gl_matrixField ι p
  exact ⟨σ, h₁, h₂⟩

theorem DefinedOver.map_gl_mem (hs : DefinedOver K s) (hp : p ∈ s) :
    GeneralLinearGroup.map ι.toRingHom p ∈ s := by
  obtain ⟨σ, hσ, e⟩ := exists_twist_gl ι p
  rw [← e]
  exact hs σ hσ hp

theorem RationalOn.map_gl_gl {f : s → GL m ℂ} (hf : RationalOn K f)
    {x x' : s} (e : GeneralLinearGroup.map ι.toRingHom x.val = x'.val) :
    GeneralLinearGroup.map ι.toRingHom (f x) = f x' := by
  obtain ⟨σ, hσ, ex, h⟩ := exists_twist_gl_matrixField ι x.val
  rw [← hf.twist_eq hσ (ex.trans e)]
  exact Units.ext (Matrix.ext fun i j => (h (hf.matrixField_le x
    (matrixField_mem K (f x) i j))).symm)

theorem RationalOn.map_gl_unit {f : s → ℂˣ} (hf : RationalOn K f)
    {x x' : s} (e : GeneralLinearGroup.map ι.toRingHom x.val = x'.val) :
    ι (f x) = f x' := by
  obtain ⟨σ, hσ, ex, h⟩ := exists_twist_gl_matrixField ι x.val
  rw [← hf.twist_eq hσ (ex.trans e)]
  exact (h (hf.unit_mem_matrixField x)).symm

theorem RationalOn.map_gl_complex {f : s → ℂ} (hf : RationalOn K f)
    {x x' : s} (e : GeneralLinearGroup.map ι.toRingHom x.val = x'.val) :
    ι (f x) = f x' := by
  obtain ⟨σ, hσ, ex, h⟩ := exists_twist_gl_matrixField ι x.val
  rw [← hf.twist_eq hσ (ex.trans e)]
  exact (h (hf.mem_matrixField x)).symm

theorem zClosureOver_map_gl (p : GL n ℂ) :
    zClosureOver K {GeneralLinearGroup.map ι.toRingHom p} = zClosureOver K {p} := by
  obtain ⟨σ, hσ, e⟩ := exists_twist_gl ι p
  rw [← e]
  exact zClosureOver_singleton_eq_of_twist hσ

theorem zClosureOver_bot {X : Type} [Preaffine X] [HasSigma X] (s : Set X) :
    zClosureOver (⊥ : IntermediateField K ℂ) s = zClosureOver K s := by
  refine Set.Subset.antisymm zClosureOver_anti (zClosureOver_anti_range ?_)
  rintro _ ⟨x, rfl⟩
  exact x.prop

end OAI.NumberTheory.Transcendence.Groups
