module

public import OAI.NumberTheory.Transcendence.Geo.QC.BaseChangeExact
public import Mathlib.LinearAlgebra.Matrix.Basis
public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import Mathlib.LinearAlgebra.TensorProduct.Basis
public import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Matrices expressing one family of vectors in terms of another

A device for chasing many cohomology comparison diagrams without too
much overhead changing bases/base rings. Keep as many raw matrix relations
as possible; push through maps, pair, compose, etc. Recover all matrix
identities by testing when the output family is linearly independent.
-/

@[expose] public section
noncomputable section

open Matrix Module
open scoped Kronecker TensorProduct

namespace OAI.NumberTheory.Transcendence

section

variable {R S : Type*} [CommRing R] [CommRing S]
variable {m n : Type*}
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- `A` expresses `x` in terms of `y`. Column vectors. -/
structure Expresses [Fintype m] (A : Matrix m n R) (x : n → M) (y : m → M) : Prop where
  eq (j) : x j = ∑ i, A i j • y i

namespace Expresses

variable [Fintype m]
variable {A : Matrix m n R} {x : n → M} {y : m → M}

lemma one [DecidableEq m] (x : m → M) : Expresses (1 : Matrix m m R) x x := by
  constructor
  intro j
  simp [Matrix.one_apply]

lemma unique (h : Expresses A x y) {B : Matrix m n R} (h' : Expresses B x y)
    (hy : LinearIndependent R y) : A = B :=
  Matrix.ext fun i j => Fintype.linearIndependent_iffₛ.mp hy _ _ ((h.eq j).symm.trans (h'.eq j)) i

lemma left_unique (h : Expresses A x y) {x' : n → M} (h' : Expresses A x' y) :
    x = x' :=
  funext fun j => (h.eq j).trans (h'.eq j).symm

lemma congr (h : Expresses A x y) {x' : n → M} {y' : m → M}
    (hx : ∀ j, x j = x' j) (hy : ∀ i, y i = y' i) :
    Expresses A x' y' := by
  rw [← funext hx, ← funext hy]
  exact h

lemma congr_left (h : Expresses A x y) {x' : n → M} (hx : ∀ j, x j = x' j) :
    Expresses A x' y :=
  h.congr hx fun _ => rfl

lemma congr_right (h : Expresses A x y) {y' : m → M} (hy : ∀ i, y i = y' i) :
    Expresses A x y' :=
  h.congr (fun _ => rfl) hy

lemma mulVec [Fintype n] (h : Expresses A x y) (v : n → R) :
    (∑ j, v j • x j) = ∑ i, (A *ᵥ v) i • y i := by
  simp_rw [h.eq, Finset.smul_sum, smul_smul, Matrix.mulVec, dotProduct, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    congrArg (· • y i) (mul_comm _ _)

lemma linearCombination [Fintype n] (h : Expresses A x y) (v : n → R) :
    Fintype.linearCombination R x v = Fintype.linearCombination R y (A *ᵥ v) :=
  h.mulVec v

lemma trans {l : Type*} [Fintype l] {B : Matrix l m R} {z : l → M}
    (h : Expresses A x y) (h' : Expresses B y z) :
    Expresses (B * A) x z :=
  ⟨fun j => (h.eq j).trans (h'.mulVec fun i => A i j)⟩

lemma inv [DecidableEq m] {x : m → M} {g : GL m R}
    (h : Expresses g.val x y) :
    Expresses (g⁻¹).val y x := by
  constructor
  intro j
  let z := fun j => ∑ i, (g⁻¹).val i j • x i
  have e : Expresses (g⁻¹).val z x := ⟨fun _ => rfl⟩
  have e' := e.trans h
  rw [Units.mul_inv] at e'
  exact congrFun ((one y).left_unique e') j

lemma mapₛₗ {N : Type*} [AddCommGroup N] [Module S N] {σ : R →+* S}
    (h : Expresses A x y) (f : M →ₛₗ[σ] N) :
    Expresses (A.map σ) (fun j => f (x j)) (fun i => f (y i)) := by
  constructor
  intro j
  rw [h.eq j, map_sum]
  exact Finset.sum_congr rfl fun i _ => f.map_smulₛₗ _ _

lemma map {N : Type*} [AddCommGroup N] [Module R N]
    (h : Expresses A x y) (f : M →ₗ[R] N) :
    Expresses A (fun j => f (x j)) (fun i => f (y i)) :=
  h.mapₛₗ f

lemma of_mapₛₗ {N : Type*} [AddCommGroup N] [Module S N] {σ : R →+* S}
    {f : M →ₛₗ[σ] N} (hf : Function.Injective f)
    (h : Expresses (A.map σ) (fun j => f (x j)) (fun i => f (y i))) :
    Expresses A x y := by
  constructor
  intro j
  apply hf
  rw [map_sum]
  refine (h.eq j).trans ?_
  exact Finset.sum_congr rfl fun i _ => (f.map_smulₛₗ _ _).symm

lemma pair
    {M' P : Type*} [AddCommGroup M'] [Module R M']
    [AddCommGroup P] [Module R P]
    {m' n' : Type*} [Fintype m']
    {A' : Matrix m' n' R} {x' : n' → M'} {y' : m' → M'}
    (h : Expresses A x y) (h' : Expresses A' x' y')
    (μ : M →ₗ[R] M' →ₗ[R] P) :
    Expresses (A ⊗ₖ A') (fun j => μ (x j.1) (x' j.2))
      (fun i => μ (y i.1) (y' i.2)) := by
  constructor
  intro ⟨j, j'⟩
  dsimp only
  rw [h.eq j, h'.eq j', map_sum μ, LinearMap.sum_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, LinearMap.smul_apply, map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i' _ => ?_
  rw [map_smul, smul_smul]
  rfl

lemma basis (b : Basis m R M) (x : n → M) :
    Expresses (b.toMatrix x) x b :=
  ⟨fun j => (b.sum_toMatrix_smul_self _ j).symm⟩

lemma basis_iff (b : Basis m R M) :
    Expresses A x b ↔ A = b.toMatrix x :=
  ⟨fun h => h.unique (basis _ _) b.linearIndependent, fun h => h.symm ▸ basis _ _⟩

lemma toMatrix [Fintype n] [DecidableEq n]
    {N : Type*} [AddCommGroup N] [Module R N]
    (b : Basis n R N) (c : Basis m R M) (f : N →ₗ[R] M) :
    Expresses (LinearMap.toMatrix b c f) (fun j => f (b j)) c := by
  rw [LinearMap.toMatrix_eq_basisToMatrix]
  exact basis _ _

lemma toMatrix_lift [Fintype n] [DecidableEq n]
    {n' : Type*} [Fintype n'] [DecidableEq n']
    {N N' : Type*} [AddCommGroup N] [Module R N] [AddCommGroup N'] [Module R N']
    (b : Basis n R N) (b' : Basis n' R N') (c : Basis m R M)
    (μ : N →ₗ[R] N' →ₗ[R] M) :
    Expresses (LinearMap.toMatrix (b.tensorProduct b') c (TensorProduct.lift μ))
      (fun j => μ (b j.1) (b' j.2)) c :=
  (toMatrix _ _ _).congr_left (by rintro ⟨j, j'⟩; simp)

lemma square
    {l n' : Type*} [Fintype l] [Fintype n']
    {B : Matrix l n' R} {f : Matrix n' n R} {g : Matrix l m R}
    {x' : n' → M} {y' : l → M}
    (h : Expresses A x y) (h' : Expresses B x' y')
    (hf : Expresses f x x') (hg : Expresses g y y')
    (hy' : LinearIndependent R y') :
    B * f = g * A :=
  (hf.trans h').unique (h.trans hg) hy'

end Expresses

/-! ## Unbundled basis predicate, for working pointwise -/

variable (R) in
/-- The family is a basis. -/
def FormsBasis (x : n → M) : Prop :=
  ∃ b : Basis n R M, (b : n → M) = x

lemma _root_.Module.Basis.formsBasis (b : Basis n R M) : FormsBasis R b :=
  ⟨b, rfl⟩

namespace FormsBasis

variable {x : n → M}

lemma congr (h : FormsBasis R x) {y : n → M} (hxy : ∀ i, x i = y i) :
    FormsBasis R y :=
  funext hxy ▸ h

lemma linearIndependent (h : FormsBasis R x) : LinearIndependent R x := by
  obtain ⟨b, rfl⟩ := h; exact b.linearIndependent

lemma span (h : FormsBasis R x) : Submodule.span R (Set.range x) = ⊤ := by
  obtain ⟨b, rfl⟩ := h; exact b.span_eq

/-- The corresponding bundled basis. -/
def basis (h : FormsBasis R x) : Basis n R M := h.choose

@[simp]
lemma coe_basis (h : FormsBasis R x) : (h.basis : n → M) = x := h.choose_spec

variable {N : Type*} [AddCommGroup N] [Module S N]
variable {σ : R →+* S}

lemma map_bc (h : FormsBasis R x) {f : M → N} (hf : IsBC σ f) :
    FormsBasis S (fun j => f (x j)) := by
  obtain ⟨b, rfl⟩ := h
  exact ⟨hf.basis b, funext (hf.basis_apply b)⟩

lemma bc_iff (h : FormsBasis R x) (f : M →ₛₗ[σ] N) :
    IsBC σ f ↔ FormsBasis S (fun j => f (x j)) := by
  refine ⟨h.map_bc, ?_⟩
  obtain ⟨b, rfl⟩ := h
  rintro ⟨c, hc⟩
  exact IsBC.of_basis b c f (fun j => congrFun hc.symm j)

lemma bijective_linearCombination [Fintype n] (h : FormsBasis R x) :
    Function.Bijective (Fintype.linearCombination R x) := by
  obtain ⟨b, rfl⟩ := h
  have he : (Fintype.linearCombination R b : _ → M) = b.equivFun.symm :=
    funext fun v => (b.equivFun_symm_apply v).symm
  exact he.symm ▸ b.equivFun.symm.bijective

lemma of_bijective_linearCombination [Fintype n]
    (h : Function.Bijective (Fintype.linearCombination R x)) :
    FormsBasis R x := by
  classical
  refine ((Pi.basisFun R n).formsBasis.map_bc
    ((IsBC.iff_bijective_id _).mpr h)).congr ?_
  intro j
  simp [Fintype.linearCombination_apply]

end FormsBasis

/-! ## GL between bases -/

variable [Fintype m] [DecidableEq m] {x y : m → M}

lemma Expresses.formsBasis {g : GL m R} (h : Expresses g.val x y)
    (hy : FormsBasis R y) : FormsBasis R x := by
  refine FormsBasis.of_bijective_linearCombination ?_
  have he : (Fintype.linearCombination R x : _ → M) =
      Fintype.linearCombination R y ∘ g.val.mulVec :=
    funext h.linearCombination
  rw [he]
  refine hy.bijective_linearCombination.comp ?_
  exact (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _
    (GeneralLinearGroup.toLin g)).bijective

variable (R) in
open Classical in
/-- Comparison matrix between two bases, with fallback. -/
def glBetween (x y : m → M) : GL m R :=
  if h : ∃ g : GL m R, Expresses g.val x y then h.choose else 1

lemma FormsBasis.expresses (hx : FormsBasis R x) (hy : FormsBasis R y) :
    Expresses (glBetween R x y).val x y := by
  obtain ⟨a, rfl⟩ := hx
  obtain ⟨b, rfl⟩ := hy
  let g : GL m R := ⟨b.toMatrix a, a.toMatrix b,
    b.toMatrix_mul_toMatrix_flip a, a.toMatrix_mul_toMatrix_flip b⟩
  have h : ∃ u : GL m R, Expresses u.val a b := ⟨g, .basis ..⟩
  rw [glBetween, dite_eq_left h]
  exact h.choose_spec

lemma Expresses.glBetween_eq {g : GL m R} (h : Expresses g.val x y)
    (hy : FormsBasis R y) :
    glBetween R x y = g :=
  Units.ext (((h.formsBasis hy).expresses hy).unique h hy.linearIndependent)

lemma FormsBasis.glBetween_self (hx : FormsBasis R x) : glBetween R x x = 1 :=
  Expresses.glBetween_eq (.one _) hx

lemma FormsBasis.glBetween_symm (hx : FormsBasis R x) (hy : FormsBasis R y) :
    glBetween R y x = (glBetween R x y)⁻¹ :=
  (hx.expresses hy).inv.glBetween_eq hx

lemma FormsBasis.glBetween_trans (hx : FormsBasis R x) (hy : FormsBasis R y)
    {z : m → M} (hz : FormsBasis R z) :
    glBetween R x z = glBetween R y z * glBetween R x y :=
  Expresses.glBetween_eq ((hx.expresses hy).trans (hy.expresses hz)) hz

lemma FormsBasis.glBetween_map (hx : FormsBasis R x) (hy : FormsBasis R y)
    {N : Type*} [AddCommGroup N] [Module S N]
    {σ : R →+* S} {f : M → N} (hf : IsBC σ f) :
    glBetween S (f ∘ x) (f ∘ y) = GeneralLinearGroup.map σ (glBetween R x y) :=
  Expresses.glBetween_eq ((hx.expresses hy).mapₛₗ hf.linearMap) (hy.map_bc hf)

lemma glBetween_val (b c : Basis m R M) :
    (glBetween R b c).val = c.toMatrix b :=
  (Expresses.basis_iff c).mp (b.formsBasis.expresses c.formsBasis)

end

end OAI.NumberTheory.Transcendence
