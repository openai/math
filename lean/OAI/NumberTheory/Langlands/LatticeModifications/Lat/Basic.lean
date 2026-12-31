module

public import OAI.NumberTheory.Langlands.LatticeModifications.Ghost.Ghost
public import OAI.NumberTheory.Langlands.BC
public import OAI.NumberTheory.Langlands.HasRank.AlgebraBasic

/-!
# Witt lattices

We allow the ambient rational module to vary as well. To avoid
automorphisms we rigidify: we regard lattices as submodules of a large
common ambient, the product over all points of the rational Witt module
over the residue field. A rigidification is thus just a choice of rational
bases pointwise.

Warning: equality of two such lattices after base change to every residue
field does *not* imply equality, if their ambient rational spans were not
assumed the same. A change of rational basis can be discontinuous.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open _root_.OAI.NumberTheory.Langlands.Witt AG

variable {p : ℕ} [Fact p.Prime] {n : ℕ}
variable {A B C : Type} [CommRing A] [CommRing B] [CommRing C]

namespace Lat

variable (p) in
/-- The ambient product. -/
abbrev Vec (n : ℕ) (A : Type) [CommRing A] := Fin n → Ghost p A

variable (p) in
abbrev Sub (n : ℕ) (A : Type) [CommRing A] := Submodule (WittVector p A) (Vec p n A)

/-- Inclusion as a semilinear map. -/
def inc (L : Sub p n A) : L →ₛₗ[algebraMap (WittVector p A) (Ghost p A)] Vec p n A where
  toFun := Subtype.val
  map_add' _ _ := rfl
  map_smul' a x := by
    ext i : 1
    exact Algebra.smul_def a (x.val i)

end Lat

variable (p) in
/-- A rigidified rank-`n` Witt lattice. The inclusion must be an
isomorphism after extending scalars to the product ring. -/
@[ext] structure Lat (n : ℕ) (A : Type) [CommRing A] where
  sub : Lat.Sub p n A
  rank : HasRank (WittVector p A) sub n
  isBC : IsBC (Lat.inc sub)

namespace Lat

lemma sub_injective : Function.Injective (sub : Lat p n A → _) :=
  fun _ _ ↦ Lat.ext

instance : PartialOrder (Lat p n A) := .lift sub sub_injective

lemma le_def {L M : Lat p n A} : L ≤ M ↔ L.sub ≤ M.sub := Iff.rfl

section Constructor

variable {R : Type} [CommRing R] {σ : R →+* WittVector p A}
  {ρ : R →+* Ghost p A} [RingHomCompTriple σ (algebraMap _ _) ρ]
  {M : Type} [AddCommGroup M] [Module R M] [ZeroCast A p] [PerfectRing A p]

lemma isBC_ofSpan {L : Sub p n A} (r : HasRank R M n)
    (f : M →ₛₗ[σ] L) (h : IsBC ((inc L).comp f : M →ₛₗ[ρ] Vec p n A))
    (span : spanMap f ⊤ = ⊤) : IsBC f :=
  IsBC.of_longer r.toFiniteProjective f _ h (Ghost.witt_injective p A) span

/-- Constructor given generators. -/
def ofSpan (L : Sub p n A) (r : HasRank R M n)
    (f : M →ₛₗ[σ] L) (h : IsBC ((inc L).comp f : M →ₛₗ[ρ] Vec p n A))
    (span : spanMap f ⊤ = ⊤) : Lat p n A where
  sub := L
  rank := r.baseChange (isBC_ofSpan r f h span)
  isBC := (isBC_ofSpan r f h span).of_comp h

end Constructor

/-- Entrywise extension. -/
def mapVec (f : A →+* B) :
    Vec p n A →ₛₗ[WittVector.map (p := p) f] Vec p n B where
  toFun x i := Ghost.map f (x i)
  map_add' _ _ := by funext; simp
  map_smul' a x := by
    funext i
    simp [Algebra.smul_def]

@[simp] lemma mapVec_apply (f : A →+* B) (x : Vec p n A) (i : Fin n) :
    mapVec f x i = Ghost.map f (x i) := rfl

-- Explicit composite via Ghost.map, for typeclass inference.
local instance (f : A →+* B) : RingHomCompTriple (WittVector.map (p := p) f)
    (algebraMap _ (Ghost p B)) ((algebraMap _ _).comp (WittVector.map f)) := ⟨rfl⟩

lemma inc_map (f : A →+* B) (L : Lat p n A) :
    IsBC ((inc _).comp (spanMapRestrict (mapVec f) L.sub)) := by
  have : RingHomCompTriple (algebraMap (WittVector p A) (Ghost p A)) (Ghost.map f)
      ((algebraMap _ _).comp (WittVector.map (p := p) f)) := ⟨RingHom.ext fun _ ↦ Ghost.map_witt _ _⟩
  exact (isBC_latEntry (Fin n) (Ghost.map f)).comp L.isBC

variable [ZeroCast B p] [PerfectRing B p]

/-- Base change a lattice by taking the span of its image. -/
def map (f : A →+* B) (L : Lat p n A) : Lat p n B :=
  ofSpan _ L.rank (spanMapRestrict (mapVec f) L.sub)
    (inc_map f L) spanMap_spanMapRestrict

lemma map_sub (f : A →+* B) (L : Lat p n A) :
    (map f L).sub = spanMap (mapVec f) L.sub := rfl

lemma map_mono (f : A →+* B) : Monotone (map (p := p) (n := n) f) :=
  fun _ _ h ↦ spanMap_mono (f := mapVec f) h

/-- Semilinear structure map. -/
def baseMap (f : A →+* B) (L : Lat p n A) :
    L.sub →ₛₗ[WittVector.map (p := p) f] (map f L).sub :=
  spanMapRestrict (mapVec f) _

@[simp] lemma baseMap_apply (f : A →+* B) (L : Lat p n A) (x : L.sub) :
    (baseMap f L x).val = mapVec f x.val := rfl

lemma isBC_baseMap (f : A →+* B) (L : Lat p n A) :
    IsBC (baseMap f L) :=
  isBC_ofSpan L.rank (spanMapRestrict (mapVec f) L.sub)
    (inc_map f L) spanMap_spanMapRestrict

@[simp] lemma map_id (L : Lat p n B) : map (RingHom.id B) L = L := by
  apply sub_injective
  have h : mapVec (p := p) (n := n) (RingHom.id B) = LinearMap.id := by
    ext x i : 2; simp; rfl
  rw [map_sub, h]
  exact spanMap_id

lemma map_comp [ZeroCast C p] [PerfectRing C p] (g : B →+* C) (f : A →+* B) (L : Lat p n A) :
    map (g.comp f) L = map g (map f L) := by
  apply sub_injective
  have : RingHomCompTriple (WittVector.map (p := p) f) (WittVector.map g)
      (WittVector.map (g.comp f)) := ⟨rfl⟩
  have h : mapVec (p := p) (n := n) (g.comp f) = (mapVec g).comp (mapVec f) := by
    ext x i : 2; simp [Ghost.map_comp]
  rw [map_sub, map_sub, map_sub, h, spanMap_comp]

end Lat
end OAI.NumberTheory.Langlands.LatticeModifications
