module

public import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.Coefficient

public import OAI.NumberTheory.Transcendence.Groups.Group.Coordinates
public import OAI.NumberTheory.Transcendence.Groups.Affine.Rational
public import OAI.NumberTheory.Transcendence.Groups.Group.Localization
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.RingTheory.MvPolynomial.Tower

/-!
# GL equations

Set-theoretic and ideal-theoretic criteria, and base change,
for the ideal `GLRelations`. We allow arbitrary subsets of GL.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.Groups

open Matrix MvPolynomial Set

variable {n : Type} [DecidableEq n] [Fintype n]
variable {s t : Set (GL n ℂ)} {x : GL n ℂ}
variable {K : Type} [Field K] [Algebra K ℂ]
variable {R : Type*} [CommRing R] [Algebra R ℂ]

/-! ## Rational regular functions -/

theorem regular_equivariantOver_GL_iff {f : GL n ℂ → ℂ} :
    Regular f ∧ EquivariantOver K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x, aeval (glEntries x) p = f x :=
  zInducing_glEntries.regular_equivariantOver_iff equivariantOver_glEntries

theorem regular_rationalOn_GL_iff (hs : DefinedOver K s) {f : s → ℂ} :
    Regular f ∧ RationalOn K f ↔
      ∃ p : MvPolynomial (Bool × n × n) K, ∀ x : s, aeval (glEntries x.val) p = f x :=
  (zInducing_glEntries.restrict s).regular_rationalOn_iff (equivariantOver_glEntries.restrict s) hs

theorem DefinedOver.exists_coeff_family {ι : Type*} [Finite ι]
    (hs : DefinedOver K s) {f : ι → s → ℂ}
    (hf : ∀ i, Regular (f i)) (hr : ∀ i, RationalOn K (f i)) :
    ∃ (e : TensorExpr) (u : e.idx n → K) (v : ι → e.idx n → K),
      ∀ i (g : s), f i g =
        (algebraMap K ℂ ∘ v i) ⬝ᵥ ((e.eval g.val).val *ᵥ (algebraMap K ℂ ∘ u)) := by
  choose p hp using fun i => (regular_rationalOn_GL_iff hs).mp ⟨hf i, hr i⟩
  obtain ⟨e, u, v, h⟩ := exists_coeff_poly_family p
  exact ⟨e, u, v, fun i g => (hp i g).symm.trans (h i g.val)⟩

/-! ## Zariski closure -/

theorem mem_zClosureOver_iff_GLRelations :
    x ∈ zClosureOver K s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosureOver_iff_polynomial equivariantOver_glEntries

theorem ZClosed.mem_iff_GLRelations (hs : ZClosed s) (hr : DefinedOver K s) :
    x ∈ s ↔ ∀ p ∈ GLRelations K s, aeval (glEntries x) p = 0 := by
  rw [← mem_zClosureOver_iff_GLRelations, hs.zClosureOver_eq hr]

theorem mem_zClosure_iff_GLRelations :
    x ∈ zClosure s ↔ ∀ p ∈ GLRelations ℂ s, aeval (glEntries x) p = 0 :=
  zInducing_glEntries.mem_zClosure_iff_polynomial

theorem GLRelations_anti (h : s ⊆ t) : GLRelations R t ≤ GLRelations R s :=
  fun _ hp _ hx => hp _ (h hx)

theorem GLRelations_le_iff :
    GLRelations K s ≤ GLRelations K t ↔ t ⊆ zClosureOver K s :=
  ⟨fun h _ hx => mem_zClosureOver_iff_GLRelations.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_iff_GLRelations.mp (h hx) _ hp⟩

theorem GLRelations_le_iff_zClosureOver :
    GLRelations K s ≤ GLRelations K t ↔ zClosureOver K t ⊆ zClosureOver K s :=
  GLRelations_le_iff.trans
    ⟨fun h => zClosureOver_minimal h zClosed_zClosureOver definedOver_zClosureOver,
      subset_zClosureOver.trans⟩

theorem GLRelations_eq_iff :
    GLRelations K s = GLRelations K t ↔ zClosureOver K s = zClosureOver K t :=
  le_antisymm_iff.trans ((and_comm.trans (and_congr
    GLRelations_le_iff_zClosureOver GLRelations_le_iff_zClosureOver)).trans le_antisymm_iff.symm)

@[simp] theorem GLRelations_zClosureOver :
    GLRelations K (zClosureOver K s) = GLRelations K s :=
  GLRelations_eq_iff.mpr zClosureOver_zClosureOver

@[simp] theorem GLRelations_zClosure :
    GLRelations R (zClosure s) = GLRelations R s :=
  le_antisymm (GLRelations_anti subset_zClosure) (fun p hp =>
    zClosure_minimal hp (regular_glEntries.mv_aeval p).zClosed_eq_zero)

/-! ## Polynomial scalar extension -/

section

variable {ι σ : Type*} {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

/-- Expand a polynomial in a basis of coefficients.
Compare `MvPolynomial.exists_basisExpansion` in `Fields.Disjoint`
(with factors in opposite order); here via tensor to save imports. -/
theorem exists_poly_sum_map (b : Module.Basis ι A B) (p : MvPolynomial σ B) :
    ∃ (I : Finset ι) (q : ι → MvPolynomial σ A),
      p = ∑ i ∈ I, b i • MvPolynomial.map (algebraMap A B) (q i) := by
  obtain ⟨z, rfl⟩ := (MvPolynomial.algebraTensorAlgEquiv A B).surjective p
  obtain ⟨q, rfl⟩ := TensorProduct.eq_repr_basis_left b z
  exact ⟨q.support, q, by simp [Finsupp.sum]⟩

theorem support_subset_of_eq_sum_map {c : ι → B} (hli : LinearIndependent A c)
    {p : MvPolynomial σ B} {I : Finset ι} {q : ι → MvPolynomial σ A}
    (hp : p = ∑ i ∈ I, c i • MvPolynomial.map (algebraMap A B) (q i))
    {i} (hi : i ∈ I) :
    (q i).support ⊆ p.support := by
  intro d hd
  rw [mem_support_iff] at hd ⊢
  intro h
  apply hd
  refine linearIndependent_iff'.mp hli I (fun j => coeff d (q j)) ?_ i hi
  simpa [hp, coeff_sum, coeff_map, Algebra.smul_def, mul_comm] using h

end

section

variable {L : Type} [Field L] [Algebra K L] [Algebra L ℂ] [IsScalarTower K L ℂ]

/-- On any defined set, polynomial relations with coefficients in an extension
split up as sums of multiples of relations over the ground field. -/
theorem DefinedOver.eq_zero_of_poly_sum
    {X : Type} [HasSigma X] {u : Set X} (hu : DefinedOver K u)
    {σ ι : Type} {g : u → σ → ℂ} (hg : RationalOn K g)
    {c : ι → L} (hli : LinearIndependent K c) {q : ι → MvPolynomial σ K} {I : Finset ι}
    (h : ∀ x, aeval (g x) (∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i)) = 0) :
    ∀ i ∈ I, ∀ x, aeval (g x) (q i) = 0 := by
  have hl' : LinearIndependent K (algebraMap L ℂ ∘ c) :=
    hli.map' (IsScalarTower.toAlgHom K L ℂ).toLinearMap
      (LinearMap.ker_eq_bot.mpr (algebraMap L ℂ).injective)
  intro i hi x
  refine congrFun (hu.eq_zero_of_sum hl' (fun i => hg.mv_aeval (q i)) ?_ i hi) x
  intro y
  simpa only [_root_.map_sum, _root_.map_mul, AlgHom.commutes, aeval_map_algebraMap,
    Algebra.smul_def, Function.comp_apply] using h y

theorem DefinedOver.mem_GLRelations_of_sum (hs : DefinedOver K s)
    {ι : Type} {c : ι → L} (hli : LinearIndependent K c)
    {q : ι → MvPolynomial (Bool × n × n) K} {I : Finset ι}
    (h : ∑ i ∈ I, c i • MvPolynomial.map (algebraMap K L) (q i) ∈ GLRelations L s) :
    ∀ i ∈ I, q i ∈ GLRelations K s :=
  fun i hi x hx => hs.eq_zero_of_poly_sum (equivariantOver_glEntries.restrict s)
    hli (fun y => h _ y.prop) i hi ⟨x, hx⟩

variable (L)

theorem DefinedOver.map_GLRelations (hs : DefinedOver K s) :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) = GLRelations L s := by
  apply le_antisymm (Ideal.map_le_iff_le_comap.mpr (comap_GLRelations K L s).symm.le)
  intro p hp
  let b := Module.Free.chooseBasis K L
  obtain ⟨I, q, rfl⟩ := exists_poly_sum_map b p
  exact Submodule.sum_mem _ fun i hi => Submodule.smul_of_tower_mem _ _
    (Ideal.mem_map_of_mem _ (hs.mem_GLRelations_of_sum b.linearIndependent hp i hi))

theorem map_GLRelations :
    (GLRelations K s).map (MvPolynomial.map (algebraMap K L)) =
      GLRelations L (zClosureOver K s) := by
  rw [← definedOver_zClosureOver.map_GLRelations L, GLRelations_zClosureOver]

end

theorem ZClosed.definedOver_iff_GLRelations (hs : ZClosed s) :
    DefinedOver K s ↔
      (GLRelations K s).map (MvPolynomial.map (algebraMap K ℂ)) = GLRelations ℂ s := by
  refine ⟨fun h => h.map_GLRelations ℂ, ?_⟩
  rw [map_GLRelations, GLRelations_eq_iff, zClosureOver_complex, zClosureOver_complex,
    zClosed_zClosureOver.zClosure_eq, hs.zClosure_eq]
  intro h
  rw [← h]
  exact definedOver_zClosureOver

section

variable (K)

theorem map_GLRelations_from_int :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) =
      GLRelations K (zClosureOver ℚ s) := by
  have : CharZero K := CharZero.of_module ℂ
  rw [← map_GLRelations, ← map_GLRelations_int, Ideal.map_map]
  congr 1
  ext <;> simp

theorem DefinedOver.map_GLRelations_from_int (hs : DefinedOver ℚ s) :
    (GLRelations ℤ s).map (MvPolynomial.map (algebraMap ℤ K)) = GLRelations K s := by
  rw [Groups.map_GLRelations_from_int, hs.zClosureOver_eq, GLRelations_zClosure]

end

theorem isModelPoint_iff {A : Type*} [CommRing A] [Algebra ℚ A]
    {x : GL n A} :
    IsModelPoint s x ↔ ∀ p ∈ GLRelations ℚ s, aeval (glEntries x) p = 0 := by
  change _ ↔ GLRelations ℚ s ≤ RingHom.ker (aeval (glEntries x))
  rw [← map_GLRelations_int, Ideal.map_le_iff_le_comap]
  simp only [SetLike.le_def, Ideal.mem_comap, RingHom.mem_ker, aeval_map_algebraMap]
  rfl

theorem mem_zClosureOver_rat_iff :
    x ∈ zClosureOver ℚ s ↔ IsModelPoint s x :=
  mem_zClosureOver_iff_GLRelations.trans isModelPoint_iff.symm

theorem ZClosed.mem_iff_isModelPoint (hs : ZClosed s) (hr : DefinedOver ℚ s) :
    x ∈ s ↔ IsModelPoint s x := by
  rw [← mem_zClosureOver_rat_iff, hs.zClosureOver_eq hr]

theorem GLRelations_int_le_iff :
    GLRelations ℤ s ≤ GLRelations ℤ t ↔ t ⊆ zClosureOver ℚ s :=
  ⟨fun h _ hx => mem_zClosureOver_rat_iff.mpr (fun _ hp => h hp _ hx),
    fun h _ hp _ hx => mem_zClosureOver_rat_iff.mp (h hx) _ hp⟩

theorem GLRelations_int_zClosureOver :
    GLRelations ℤ (zClosureOver ℚ s) = GLRelations ℤ s :=
  le_antisymm (GLRelations_anti subset_zClosureOver) (GLRelations_int_le_iff.mpr Subset.rfl)

end OAI.NumberTheory.Transcendence.Groups
