module

public import OAI.NumberTheory.Transcendence.Geo.Betti.Lattice
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! # Integral bases and coordinates

When a basis spans the lattice image of an integral model (possibly
with torsion), we call it integral. One has a surjective integral
coordinate vector map to the free module.

The API includes transport to another model over the same or larger
ring, and expressing operators integrally in such coordinates. This
is used e.g. for passing between Betti lattices and ℓ-adic lattices.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open Module Function Set

variable {R K M V n : Type*}
  [CommRing R] [Field K] [AddCommGroup M] [Module R M]
  [AddCommGroup V] [Module K V] [Module R V]

/-- The basis spans the lattice/model image. -/
def IntegralBasis (f : M →ₗ[R] V) (b : Basis n K V) : Prop :=
  RespectsLattice (LinearMap.range f) b

namespace IntegralBasis

variable {f : M →ₗ[R] V} {b : Basis n K V}

theorem lift (h : IntegralBasis f b) (i : n) : ∃ x, f x = b i :=
  RespectsLattice.mem h i

theorem reindex (h : IntegralBasis f b) {m : Type*} (e : n ≃ m) :
    IntegralBasis f (b.reindex e) :=
  RespectsLattice.reindex h e

variable [Algebra R K] [IsScalarTower R K V] [IsDomain R] [IsFractionRing R K]

theorem coord_exists (h : IntegralBasis f b) (x : M) (i : n) :
    ∃ a, algebraMap R K a = b.repr (f x) i :=
  (RespectsLattice.mem_iff h).mp (LinearMap.mem_range_self f x) i

/-- Integral coordinates. -/
def coords (h : IntegralBasis f b) : M →ₗ[R] (n → R) where
  toFun x i := (h.coord_exists x i).choose
  map_add' x y := by
    funext i
    apply IsFractionRing.injective R K
    rw [Pi.add_apply, map_add (algebraMap R K), (h.coord_exists _ _).choose_spec,
      (h.coord_exists _ _).choose_spec, (h.coord_exists _ _).choose_spec,
      map_add, map_add, Finsupp.add_apply]
  map_smul' a x := by
    funext i
    apply IsFractionRing.injective R K
    simp only [RingHom.id_apply, Pi.smul_apply, smul_eq_mul, map_mul,
      (h.coord_exists _ _).choose_spec]
    rw [map_smul, ← IsScalarTower.algebraMap_smul K, map_smul,
      Finsupp.smul_apply, smul_eq_mul]

theorem coords_apply (h : IntegralBasis f b) (x : M) (i : n) :
    algebraMap R K (h.coords x i) = b.repr (f x) i :=
  (h.coord_exists x i).choose_spec

theorem coords_eq_iff (h : IntegralBasis f b) {x y : M} :
    h.coords x = h.coords y ↔ f x = f y := by
  rw [funext_iff, ← b.repr.injective.eq_iff, Finsupp.ext_iff]
  simp_rw [← h.coords_apply, (IsFractionRing.injective R K).eq_iff]

theorem coords_single_iff (h : IntegralBasis f b) [DecidableEq n] (x : M) (i : n) :
    h.coords x = Pi.single i 1 ↔ f x = b i := by
  rw [funext_iff, ← b.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun j ↦ ?_
  rw [← h.coords_apply, Basis.repr_self]
  rw [← (IsFractionRing.injective R K).eq_iff]
  by_cases i = j <;> simp [*, eq_comm]

theorem coords_eq_iff_sum [Fintype n] (h : IntegralBasis f b) (x : M) (c : n → R) :
    h.coords x = c ↔ f x = ∑ i, c i • b i := by
  classical
  rw [funext_iff, ← b.repr.injective.eq_iff, Finsupp.ext_iff]
  refine forall_congr' fun i ↦ ?_
  simp_rw [← IsScalarTower.algebraMap_smul K (c _)]
  rw [← (IsFractionRing.injective R K).eq_iff, h.coords_apply]
  congr! 2
  simp only [map_sum, map_smul, Basis.repr_self, Finsupp.finsetSum_apply]
  simp [Finsupp.single_apply, Algebra.smul_def]

theorem coords_surjective (h : IntegralBasis f b) [Finite n] : Surjective h.coords := by
  let := Fintype.ofFinite n
  choose y hy using h.lift
  exact fun c ↦ ⟨∑ i, c i • y i, (h.coords_eq_iff_sum ..).mpr (by simp [hy])⟩

section Transport

variable {S L N W : Type*} [CommRing S] [Field L] [AddCommGroup N] [Module S N]
  [AddCommGroup W] [Module L W] [Module S W] [Module R W] [Algebra R S]
  [IsScalarTower R S W]
  {g : N →ₗ[S] W} {c : Basis n L W}

omit [Algebra R K] [IsScalarTower R K V] [IsDomain R] [IsFractionRing R K] in
theorem transport (h : IntegralBasis f b)
    (u : M → N) (v : V →ₗ[R] W) (hv : ∀ x, g (u x) = v (f x))
    (hu : Submodule.span S (range u) = ⊤) (hc : ∀ i, c i = v (b i)) :
    IntegralBasis g c := by
  unfold IntegralBasis RespectsLattice at *
  have key : Submodule.span R (range c) = Submodule.span R (range (g ∘ u)) := by
    rw [show ⇑c = v ∘ b from funext hc, range_comp, ← Submodule.map_span, h,
      show g ∘ u = v ∘ f from funext hv]
    exact (Submodule.span_eq _).symm.trans
      (congrArg _ (range_comp v f).symm)
  rw [← Submodule.span_span_of_tower R, key, Submodule.span_span_of_tower, range_comp,
    ← Submodule.map_span, hu, Submodule.map_top]

variable [Algebra S L] [IsScalarTower S L W] [IsDomain S] [IsFractionRing S L]

theorem coords_map (h : IntegralBasis f b) (h' : IntegralBasis g c) [Finite n]
    (u : M → N) (v : V →ₗ[R] W) (hv : ∀ x, g (u x) = v (f x))
    (hc : ∀ i, c i = v (b i)) (x : M) :
    h'.coords (u x) = algebraMap R S ∘ h.coords x := by
  let := Fintype.ofFinite n
  rw [h'.coords_eq_iff_sum, hv]
  calc
    _ = v (∑ i, h.coords x i • b i) := congrArg v ((h.coords_eq_iff_sum ..).mp rfl)
    _ = _ := by simp [map_sum, hc]

end Transport

open Matrix

section Operators
variable {N W m : Type*} [AddCommGroup N] [Module R N]
  [AddCommGroup W] [Module K W] [Module R W] [IsScalarTower R K W]
  {g : N →ₗ[R] W} {c : Basis m K W} [DecidableEq n] [Fintype n] [Fintype m]

omit [IsScalarTower R K V] in
theorem exists_matrix (h : IntegralBasis f b) (h' : IntegralBasis g c)
    (u : M → N) (v : V →ₗ[K] W) (hv : ∀ x, g (u x) = v (f x)) :
    ∃ A : Matrix m n R, A.map (algebraMap R K) = LinearMap.toMatrix b c v := by
  choose y hy using h.lift
  exact ⟨.of (fun i j ↦ h'.coords (u (y j)) i), by
    ext i j; rw [LinearMap.toMatrix_apply, Matrix.map_apply, of_apply, h'.coords_apply, hv, hy]⟩

theorem mulVec_coords (h : IntegralBasis f b) (h' : IntegralBasis g c)
    (v : V →ₗ[K] W) {A : Matrix m n R} (hA : A.map (algebraMap R K) = LinearMap.toMatrix b c v)
    {x : M} {y : N} (hv : g y = v (f x)) :
    A *ᵥ h.coords x = h'.coords y := by
  funext i
  apply IsFractionRing.injective R K
  rw [RingHom.map_mulVec, hA, h'.coords_apply, hv,
    show algebraMap R K ∘ h.coords x = b.repr (f x) from funext (h.coords_apply x),
    LinearMap.toMatrix_mulVec_repr]

end Operators

end IntegralBasis

end OAI.NumberTheory.Transcendence
