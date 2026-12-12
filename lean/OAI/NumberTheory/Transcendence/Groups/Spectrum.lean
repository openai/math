module

public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import OAI.NumberTheory.Transcendence.Groups.RSys.Matrix
import Mathlib.Algebra.MonoidAlgebra.Support
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import OAI.NumberTheory.Transcendence.Shared.SpecCycle

/-!
# Eigenvalues on matrix operations

Includes characteristic polynomial divisibility along exact sequences,
and eigenvalues of tensor products, over algebraically closed fields
of characteristic zero. Uses spectral cycles.
-/

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix
open Function (Injective Surjective Bijective Exact)

variable {K : Type*} [Field K]

section

open SpecCycle

private lemma dvd_of_le_cycle [IsAlgClosed K] {p q : Polynomial K} (hp : p ≠ 0)
    (h : rootCycle p ≤ rootCycle q) : p ∣ q := by
  classical
  apply (IsAlgClosed.splits _).dvd_of_roots_le_roots hp
  rw [Multiset.le_iff_count]
  simpa only [le_coeff, coeff_rootCycle, Polynomial.count_roots, Int.ofNat_le] using h

private lemma rootCycle_mul {p q : Polynomial K} (hp : p ≠ 0) (hq : q ≠ 0) :
    rootCycle (p * q) = rootCycle p + rootCycle q := by
  rw [rootCycle, Polynomial.roots_mul (mul_ne_zero hp hq), Multiset.map_add,
    Multiset.sum_add, rootCycle, rootCycle]

open scoped Pointwise in
private lemma eAtom_le_mul {x y : SpecCycle K} (hx : 0 ≤ x) (hy : 0 ≤ y) {c : K} :
    eAtom c ≤ x * y ↔ ∃ a b, eAtom a ≤ x ∧ eAtom b ≤ y ∧ a * b = c := by
  classical
  constructor
  · rw [eAtom_le (mul_nonneg hx hy), ← Finsupp.mem_support_iff]
    intro h
    obtain ⟨a, ha, b, hb, e⟩ :=
      Finset.mem_mul.mp (MonoidAlgebra.support_coeff_mul_subset x y h)
    exact ⟨a, b, (eAtom_le hx).mpr (Finsupp.mem_support_iff.mp ha),
      (eAtom_le hy).mpr (Finsupp.mem_support_iff.mp hb), e⟩
  · rintro ⟨a, b, ha, hb, rfl⟩
    rw [map_mul]
    exact mul_le_mul ha hb (eAtom_nonneg _) hx

variable {U V W : Type*} [AddCommGroup U] [AddCommGroup V] [AddCommGroup W]
  [Module K U] [Module K V] [Module K W]
  [Module.Finite K U] [Module.Finite K V] [Module.Finite K W]

private lemma cycle_le_exact [IsAlgClosed K] [CharZero K]
    {x : Module.End K U} {y : Module.End K V} {z : Module.End K W}
    {f : U →ₗ[K] V} {g : V →ₗ[K] W}
    (hf : f ∘ₗ x = y ∘ₗ f) (hg : g ∘ₗ y = z ∘ₗ g) (hex : Exact f g) :
    specCycle y ≤ specCycle x + specCycle z := by
  let u : Module.End K (LinearMap.range f) := y.restrict (by
    rintro _ ⟨v, rfl⟩
    exact ⟨x v, DFunLike.congr_fun hf v⟩)
  have h : specCycle u ≤ specCycle x :=
    specCycle_le_of_surjective f.surjective_rangeRestrict
      (LinearMap.ext fun v => Subtype.ext (DFunLike.congr_fun hf v))
  have e : Exact (LinearMap.range f).subtype g := fun v =>
    (hex v).trans ⟨fun h => ⟨⟨v, h⟩, rfl⟩, by rintro ⟨w, rfl⟩; exact w.2⟩
  exact ((sub_le_iff_le_add').mp
    (specCycle_exact_le (f := u) (LinearMap.range f).subtype_injective e rfl hg)).trans
      (add_le_add_left h _)

end

variable {n m k : Type*} [DecidableEq n] [Fintype n]
  [DecidableEq m] [Fintype m] [DecidableEq k] [Fintype k]
variable {x : Matrix n n K} {y : Matrix m m K} {z : Matrix k k K}
variable {f : Matrix m n K} {g : Matrix k m K}

private lemma comm_toLin (hf : f * x = y * f) :
    toLin' f ∘ₗ toLin' x = toLin' y ∘ₗ toLin' f := by
  rw [← toLin'_mul, ← toLin'_mul, hf]

public section

section algclosed

open SpecCycle

variable [IsAlgClosed K] [CharZero K]

lemma charpoly_dvd_of_injective (hf : f * x = y * f) (hi : Injective f.mulVec) :
    x.charpoly ∣ y.charpoly := by
  apply dvd_of_le_cycle x.charpoly_monic.ne_zero
  rw [← charpoly_toLin', ← charpoly_toLin']
  exact specCycle_le_of_injective hi (comm_toLin hf)

lemma charpoly_dvd_of_surjective (hf : f * x = y * f) (hs : Surjective f.mulVec) :
    y.charpoly ∣ x.charpoly := by
  apply dvd_of_le_cycle y.charpoly_monic.ne_zero
  rw [← charpoly_toLin', ← charpoly_toLin']
  exact specCycle_le_of_surjective hs (comm_toLin hf)

lemma charpoly_eq_of_bijective (hf : f * x = y * f) (hb : Bijective f.mulVec) :
    x.charpoly = y.charpoly := by
  rw [← charpoly_toLin', ← charpoly_toLin', ← specCycle_inj]
  exact specCycle_of_bijective hb (comm_toLin hf)

lemma charpoly_dvd_exact (hf : f * x = y * f) (hg : g * y = z * g)
    (hex : Exact f.mulVec g.mulVec) :
    y.charpoly ∣ x.charpoly * z.charpoly := by
  apply dvd_of_le_cycle y.charpoly_monic.ne_zero
  rw [rootCycle_mul x.charpoly_monic.ne_zero z.charpoly_monic.ne_zero]
  simp only [← charpoly_toLin']
  exact cycle_le_exact (comm_toLin hf) (comm_toLin hg) hex

lemma charpoly_exact (hf : f * x = y * f) (hg : g * y = z * g)
    (hi : Injective f.mulVec) (hs : Surjective g.mulVec) (hex : Exact f.mulVec g.mulVec) :
    y.charpoly = x.charpoly * z.charpoly := by
  apply rootCycle_inj (IsAlgClosed.splits _) y.charpoly_monic
    (IsAlgClosed.splits _) (x.charpoly_monic.mul z.charpoly_monic)
  rw [rootCycle_mul x.charpoly_monic.ne_zero z.charpoly_monic.ne_zero]
  simp only [← charpoly_toLin']
  exact specCycle_exact hi hs hex (comm_toLin hf) (comm_toLin hg)

open scoped Kronecker TensorProduct

lemma isRoot_charpoly_kronecker {a : K} :
    (x ⊗ₖ y).charpoly.IsRoot a ↔
      ∃ b c, x.charpoly.IsRoot b ∧ y.charpoly.IsRoot c ∧ b * c = a := by
  have hc : rootCycle (x ⊗ₖ y).charpoly = rootCycle x.charpoly * rootCycle y.charpoly := by
    simp only [← charpoly_toLin']
    change specCycle (toLin' (x ⊗ₖ y)) = specCycle (toLin' x) * specCycle (toLin' y)
    rw [← specCycle_tensor]
    refine Eq.symm (specCycle_of_bijective (i := (vecTensorEquiv n m K).toLinearMap)
      (vecTensorEquiv n m K).bijective (LinearMap.ext fun t => ?_))
    exact (kronecker_mulVec_vecTensorEquiv x y t).symm
  rw [← eAtom_le_rootCycle (x ⊗ₖ y).charpoly_monic.ne_zero, hc,
    eAtom_le_mul (rootCycle_nonneg _) (rootCycle_nonneg _)]
  simp only [eAtom_le_rootCycle x.charpoly_monic.ne_zero, eAtom_le_rootCycle y.charpoly_monic.ne_zero]

end algclosed

variable {a : K}

lemma isRoot_charpoly_pow [IsAlgClosed K] (k : ℕ) :
    (x ^ k).charpoly.IsRoot a ↔ ∃ b, x.charpoly.IsRoot b ∧ b ^ k = a := by
  simp only [← mem_spectrum_iff_isRoot_charpoly]
  rcases isEmpty_or_nonempty n with h|h
  · simp [spectrum.of_subsingleton]
  · rw [spectrum.map_pow_of_nonempty (spectrum.nonempty_of_isAlgClosed_of_finiteDimensional K x)]
    rfl

lemma isRoot_charpoly_smul (r : Kˣ) :
    (r • x).charpoly.IsRoot a ↔ ∃ b, x.charpoly.IsRoot b ∧ r.val * b = a := by
  simp only [← mem_spectrum_iff_isRoot_charpoly]
  constructor
  · intro h
    refine ⟨r⁻¹ • a, (spectrum.smul_mem_smul_iff (r := r)).mp ?_, smul_inv_smul r a⟩
    rwa [smul_inv_smul]
  · rintro ⟨b, hb, rfl⟩
    exact (spectrum.smul_mem_smul_iff (r := r)).mpr hb

lemma charpoly_unit (x : Matrix Unit Unit K) :
    x.charpoly = Polynomial.X - Polynomial.C (x () ()) := by
  rw [charpoly, det_unique]
  simp

lemma isRoot_charpoly_unit {x : Matrix Unit Unit K} :
    x.charpoly.IsRoot a ↔ a = x () () := by
  simp [charpoly_unit, Polynomial.IsRoot, sub_eq_zero]

lemma not_isRoot_charpoly_of_isEmpty [IsEmpty n] : ¬ x.charpoly.IsRoot a := by
  simp

lemma isRoot_charpoly_one :
    (1 : Matrix n n K).charpoly.IsRoot a ↔ Nonempty n ∧ a = 1 := by
  rcases isEmpty_or_nonempty n with h|h
  · simp
  · simp [charpoly_one, Polynomial.IsRoot, Fintype.card_ne_zero, sub_eq_zero, h]

lemma isRoot_charpoly_iff :
    x.charpoly.IsRoot a ↔ ∃ v, v ≠ 0 ∧ x *ᵥ v = a • v := by
  rw [← charpoly_toLin', ← Module.End.hasEigenvalue_iff_isRoot_charpoly]
  constructor
  · intro h
    obtain ⟨v, hv⟩ := h.exists_hasEigenvector
    exact ⟨v, hv.2, Module.End.mem_eigenspace_iff.mp hv.1⟩
  · rintro ⟨v, hv, he⟩
    exact Module.End.hasEigenvalue_of_hasEigenvector ⟨Module.End.mem_eigenspace_iff.mpr he, hv⟩

variable {u : GL n K} {v : GL m K}

lemma ne_zero_of_isRoot_charpoly_gl (h : u.val.charpoly.IsRoot a) : a ≠ 0 := by
  rintro rfl
  exact (spectrum.zero_notMem_iff K).mpr u.isUnit (mem_spectrum_iff_isRoot_charpoly.mpr h)

lemma charpoly_glSum :
    (glSum (u, v)).val.charpoly = u.val.charpoly * v.val.charpoly :=
  charpoly_fromBlocks_zero₁₂ ..

lemma isRoot_charpoly_glSum :
    (glSum (u, v)).val.charpoly.IsRoot a ↔
      u.val.charpoly.IsRoot a ∨ v.val.charpoly.IsRoot a := by
  rw [charpoly_glSum, Polynomial.IsRoot.def, Polynomial.eval_mul, mul_eq_zero]
  rfl

lemma isRoot_charpoly_glTens [IsAlgClosed K] [CharZero K] :
    (glTens (u, v)).val.charpoly.IsRoot a ↔
      ∃ b c, u.val.charpoly.IsRoot b ∧ v.val.charpoly.IsRoot c ∧ b * c = a :=
  isRoot_charpoly_kronecker

lemma isRoot_charpoly_inv :
    (u⁻¹).val.charpoly.IsRoot a ↔ u.val.charpoly.IsRoot a⁻¹ := by
  simp only [← mem_spectrum_iff_isRoot_charpoly, spectrum.inv₀_mem_iff]

lemma isRoot_charpoly_glDual :
    (glDual u).val.charpoly.IsRoot a ↔ u.val.charpoly.IsRoot a⁻¹ := by
  rw [glDual_val, charpoly_transpose, isRoot_charpoly_inv]

end

end OAI.NumberTheory.Transcendence.Groups
