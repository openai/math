module

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
public import OAI.NumberTheory.Langlands.HasRank
public import OAI.NumberTheory.Langlands.SpanMap

import OAI.NumberTheory.Langlands.HasRank.Spanning
import OAI.NumberTheory.Langlands.IsBCBasis

/-!
# Lattices in free ambient and frames

For an injective algebra map `A → R` we consider free `A`-lattices
in `R^n` with bases invertible over `R`, identified with cosets
of `GL n A` in `GL n R`. `Columns.span A g` is the column span
over `A`.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Columns

open Function Matrix

variable {ι : Type} [Fintype ι] [DecidableEq ι]
  {A R : Type} [CommRing A] [CommRing R] [Algebra A R]
  {L M : Submodule A (ι → R)}

/-- Matrix units as linear equivalences. -/
def lin : (Matrix ι ι R)ˣ ≃* ((ι → R) ≃ₗ[R] (ι → R)) :=
  GeneralLinearGroup.toLin.trans (LinearMap.GeneralLinearGroup.generalLinearEquiv _ _)

lemma lin_apply (x : (Matrix ι ι R)ˣ) (v : ι → R) :
    lin x v = x.val *ᵥ v := rfl

section

variable (A) (g : (Matrix ι ι R)ˣ)

/-- Form a vector at given coordinates. -/
def build : (ι → A) →ₗ[A] (ι → R) :=
  ((lin g).restrictScalars A).toLinearMap ∘ₗ
    { toFun := fun x => algebraMap A R ∘ x
      map_add' := by intros; ext; simp
      map_smul' := by intros; ext; simp [Algebra.smul_def] }
lemma build_apply (x : ι → A) :
    build A g x = g.val *ᵥ (algebraMap A R ∘ x) := rfl

@[simp]
lemma build_single (i : ι) :
    build A g (Pi.single i 1) = g.val.col i := by
  rw [build_apply, show algebraMap A R ∘ Pi.single i 1 = Pi.single i 1 from funext fun j =>
    by by_cases h : j = i <;> simp [h], mulVec_single]
  simp

lemma build_injective (h : Injective (algebraMap A R)) : Injective (build A g) :=
  fun _ _ e => funext fun i => h (congrFun ((lin g).injective e) i)

/-- Column span over `A`. -/
def span : Submodule A (ι → R) := (build A g).range

lemma span_eq : span A g = Submodule.span A (Set.range g.val.col) := by
  have e : build A g ∘ Pi.basisFun A ι = g.val.col := by ext; simp
  rw [← e, Set.range_comp, ← Submodule.map_span, Module.Basis.span_eq, Submodule.map_top]
  rfl

lemma build_mem (x : ι → A) : build A g x ∈ span A g := ⟨_,rfl⟩

lemma col_mem (i : ι) : g.val.col i ∈ span A g := by
  rw [← build_single A]; exact build_mem ..

end

variable {g : (Matrix ι ι R)ˣ}

/-- Inclusion, semilinear. -/
def inc (L : Submodule A (ι → R)) :
    L →ₛₗ[algebraMap A R] (ι → R) where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' a x := funext fun i => Algebra.smul_def a (x.val i)
/-- Coordinates. Also for a lattice identified as the column span. -/
def coords (h : Injective (algebraMap A R)) (e : span A g = L) :
    L ≃ₗ[A] (ι → A) :=
  (LinearEquiv.ofInjective (build A g) (build_injective _ _ h) ≪≫ₗ
    LinearEquiv.ofEq _ _ e).symm

@[simp]
lemma coords_symm (h : Injective (algebraMap A R)) (e : span A g = L) (x : ι → A) :
    ((coords h e).symm x).val = build A g x := rfl

@[simp]
lemma build_coords (h : Injective (algebraMap A R)) (e : span A g = L) (x : L) :
    build A g (coords h e x) = x.val :=
  congrArg Subtype.val ((coords h e).symm_apply_apply _)

lemma rank (h : Injective (algebraMap A R)) (g : (Matrix ι ι R)ˣ) :
    HasRank A (span A g) (Nat.card ι) :=
  (HasRank.pi ..).equiv (coords h rfl).symm

omit [Fintype ι] [DecidableEq ι] in
private def entry (A R : Type) [CommRing A] [CommRing R] [Algebra A R] :
    (ι → A) →ₛₗ[algebraMap A R] (ι → R) where
  toFun v := algebraMap A R ∘ v
  map_add' _ _ := by ext; simp
  map_smul' _ _ := by ext; simp

omit [DecidableEq ι] in
private lemma entry_isBC : IsBC (entry A R (ι := ι)) := by
  classical
  refine IsBC.of_basis (Pi.basisFun A ι) (Pi.basisFun R ι) ?_
  intro i
  simp only [Pi.basisFun_apply]
  ext j
  change algebraMap A R _ = _
  by_cases h : j = i <;> simp [h]
lemma isBC (h : Injective (algebraMap A R)) (g : (Matrix ι ι R)ˣ) :
    IsBC (inc (span A g)) := by
  apply (IsBC.equiv (coords (g := g) h rfl).symm).of_comp
  exact (IsBC.equiv (lin g)).comp entry_isBC

lemma exists_build (hL : IsBC (inc L)) (e : L ≃ₗ[A] (ι → A)) :
    ∃ g, span A g = L ∧ ∀ x, build A g (e x) = x.val := by
  let d := entry_isBC.compare (hL.comp (IsBC.equiv e.symm))
  obtain ⟨g,hg⟩ := lin.surjective d
  have a (x) : build A g (e x) = x.val := by
    change lin g (entry A R (e x)) = _
    rw [hg, IsBC.compare_apply]
    change (e.symm (e x)).val = _
    rw [e.symm_apply_apply]
  refine ⟨g, le_antisymm ?_ (fun x hx => ⟨_, a ⟨x,hx⟩⟩), a⟩
  rintro _ ⟨y,rfl⟩
  obtain ⟨x,rfl⟩ := e.surjective y
  rw [a]; exact x.property

lemma exists_span [IsLocalRing A] (hL : IsBC (inc L)) (h : HasRank A L (Nat.card ι)) :
    ∃ g, span A g = L := by
  obtain ⟨b⟩ := h.local_basis
  obtain ⟨g,e,_⟩ := exists_build hL b.equivFun
  exact ⟨g,e⟩
section ChangeBasis

/-- Changing coordinates, also when the relative matrix is not invertible over `A`. -/
lemma build_change {g' : (Matrix ι ι R)ˣ} {D : Matrix ι ι A}
    (he : g.val * (algebraMap A R).mapMatrix D = g'.val) (x : ι → A) :
    build A g' x = build A g (D *ᵥ x) := by
  rw [build_apply, ← he, build_apply, ← mulVec_mulVec]
  congr 1
  exact (funext ((algebraMap A R).map_mulVec D x)).symm

lemma build_mul_map (g : (Matrix ι ι R)ˣ) (a : (Matrix ι ι A)ˣ) (x : ι → A) :
    build A (g * GeneralLinearGroup.map (algebraMap A R) a) x =
      build A g (lin a x) :=
  build_change (D := a.val) rfl x

@[simp]
lemma span_mul_map (g : (Matrix ι ι R)ˣ) (a : (Matrix ι ι A)ˣ) :
    span A (g * GeneralLinearGroup.map (algebraMap A R) a) = span A g := by
  apply le_antisymm
  · rintro _ ⟨_,rfl⟩
    rw [build_mul_map]
    exact build_mem ..
  · rintro _ ⟨x,rfl⟩
    obtain ⟨_,rfl⟩ := (lin a).surjective x
    rw [← build_mul_map]
    exact build_mem ..

lemma span_eq_iff (h : Injective (algebraMap A R)) {g' : (Matrix ι ι R)ˣ} :
    span A g = span A g' ↔
      ∃ a, g * GeneralLinearGroup.map (algebraMap A R) a = g' := by
  constructor
  · intro e
    obtain ⟨a,ha⟩ := lin.surjective ((coords h rfl).symm.trans (coords h e))
    refine ⟨a, Units.ext (Matrix.ext fun i j => ?_)⟩
    change (g * GeneralLinearGroup.map (algebraMap A R) a).val.col j i = g'.val.col j i
    rw [← build_single A, build_mul_map, ha, LinearEquiv.trans_apply,
      build_coords, coords_symm, build_single]
  · rintro ⟨_,rfl⟩
    exact (span_mul_map ..).symm

lemma span_le_iff {g' : (Matrix ι ι R)ˣ} :
    span A g' ≤ span A g ↔ ∃ D, g.val * (algebraMap A R).mapMatrix D = g'.val := by
  constructor
  · intro h
    choose f hf using fun j =>
      (show ∃ v, build A g v = g'.val.col j from h (col_mem _ _ j))
    exact ⟨Matrix.of (fun i j => f j i), Matrix.ext (fun i j => congrFun (hf j) i)⟩
  · rintro ⟨D,hD⟩ _ ⟨x,rfl⟩
    rw [build_change hD]; exact build_mem ..

end ChangeBasis
lemma spanMap_span {B S : Type} [CommRing B] [CommRing S] [Algebra B S]
    {σ : A →+* B} {g' : (Matrix ι ι S)ˣ}
    (u : (ι → R) →ₛₗ[σ] (ι → S)) (h : ∀ j, u (g.val.col j) = g'.val.col j) :
    spanMap u (span A g) = span B g' := by
  apply le_antisymm
  · rw [spanMap_le, span_eq A, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    exact Submodule.mem_comap.mpr (by rw [h]; exact col_mem ..)
  · rw [span_eq B, Submodule.span_le]
    rintro _ ⟨j,rfl⟩
    rw [← h]; exact mem_spanMap (col_mem ..)

lemma span_mul (A : Type) [CommRing A] [Algebra A R] (h g : (Matrix ι ι R)ˣ) :
    span A (h * g) =
      (span A g).map ((lin h).restrictScalars A).toLinearMap := by
  rw [← spanMap_eq_map]
  exact (spanMap_span _ (fun _ => rfl)).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Columns
