module

public import OAI.NumberTheory.Langlands.WD.Map
public import OAI.NumberTheory.Langlands.FRep.ScalarBasic

/-!
# Basic functoriality of scalar extension (WD)

The `baseChange` API is best suited for low-level work with tensors; the
`map` API (along an explicit homomorphism of fields) supports much of
the same high-level reasoning and is more convenient for iterated scalar
extensions.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands.WD

open scoped TensorProduct

variable {k l m : Type} {G : Type} [Field k] [Field l] [Field m] [CharZero k]
  [CharZero l] [CharZero m] [Group G] [TopologicalSpace G] [WeilDegree G]
  (X Y Z : WD k G)

section Algebra

variable (l) [Algebra k l]

theorem ρ_baseChange_tmul (g : G) (c : l) (x : X) :
    (X.baseChange l).r.ρ g (c ⊗ₜ[k] x) = c ⊗ₜ[k] X.r.ρ g x :=
  LinearMap.baseChange_tmul _ _ _

/-- Canonical map to the scalar extension. -/
def toBaseChange : X →ₛₗ[algebraMap k l] X.baseChange l :=
  extendSL k l X

theorem isBC_toBaseChange : IsBC (X.toBaseChange l) :=
  isBC_extendSL _ _ _

@[simp] theorem ρ_toBaseChange (g : G) (x : X) :
    (X.baseChange l).r.ρ g (X.toBaseChange l x) = X.toBaseChange l (X.r.ρ g x) :=
  X.ρ_baseChange_tmul l g 1 x

theorem N_baseChange_tmul (c : l) (x : X) :
    (X.baseChange l).N (c ⊗ₜ[k] x) = c ⊗ₜ[k] X.N x :=
  LinearMap.baseChange_tmul _ _ _

@[simp] theorem N_toBaseChange (x : X) :
    (X.baseChange l).N (X.toBaseChange l x) = X.toBaseChange l (X.N x) :=
  X.N_baseChange_tmul l 1 x

variable {X Y Z}

/-- Extend an intertwiner. -/
def Hom.baseChange (f : X.Hom Y) : (X.baseChange l).Hom (Y.baseChange l) :=
  ⟨f.r.baseChange l, by
    have h : f.r.toLinearMap ∘ₗ X.N = Y.N ∘ₗ f.r.toLinearMap :=
      LinearMap.ext f.map_N
    have h' := congrArg (LinearMap.baseChange l) h
    rw [LinearMap.baseChange_comp, LinearMap.baseChange_comp] at h'
    exact DFunLike.congr_fun h'⟩

theorem Hom.baseChange_tmul (f : X.Hom Y) (c : l) (x : X) :
    f.baseChange l (c ⊗ₜ[k] x) = c ⊗ₜ[k] f x :=
  LinearMap.baseChange_tmul _ _ _

@[simp] theorem Hom.baseChange_toBaseChange (f : X.Hom Y) (x : X) :
    f.baseChange l (X.toBaseChange l x) = Y.toBaseChange l (f x) :=
  f.baseChange_tmul l 1 x

/-- Extend an isomorphism. -/
def Equiv.baseChange (e : X.Equiv Y) : (X.baseChange l).Equiv (Y.baseChange l) :=
  ⟨e.r.baseChange l, (e.toHom.baseChange l).map_N⟩

theorem Equiv.baseChange_tmul (e : X.Equiv Y) (c : l) (x : X) :
    e.baseChange l (c ⊗ₜ[k] x) = c ⊗ₜ[k] e x :=
  Hom.baseChange_tmul l e.toHom c x

@[simp] theorem Equiv.baseChange_toBaseChange (e : X.Equiv Y) (x : X) :
    e.baseChange l (X.toBaseChange l x) = Y.toBaseChange l (e x) :=
  e.baseChange_tmul l 1 x

theorem Iso.baseChange : X.Iso Y → (X.baseChange l).Iso (Y.baseChange l)
  | ⟨e⟩ => ⟨e.baseChange l⟩

end Algebra

section RingHom

variable (σ : k →+* l)

/-- Canonical map to the scalar extension. -/
def toMap : X →ₛₗ[σ] X.map σ :=
  letI := σ.toAlgebra
  X.toBaseChange l

theorem isBC_toMap : IsBC (X.toMap σ) :=
  letI := σ.toAlgebra
  X.isBC_toBaseChange l

@[simp] theorem ρ_toMap (g : G) (x : X) :
    (X.map σ).r.ρ g (X.toMap σ x) = X.toMap σ (X.r.ρ g x) :=
  letI := σ.toAlgebra
  X.ρ_toBaseChange l g x

@[simp] theorem N_toMap (x : X) :
    (X.map σ).N (X.toMap σ x) = X.toMap σ (X.N x) :=
  letI := σ.toAlgebra
  X.N_toBaseChange l x

variable {X Y Z}

/-- Extend an intertwiner. -/
def Hom.map (f : X.Hom Y) : (X.map σ).Hom (Y.map σ) :=
  letI := σ.toAlgebra
  f.baseChange l

@[simp] theorem Hom.map_toMap (f : X.Hom Y) (x : X) :
    f.map σ (X.toMap σ x) = Y.toMap σ (f x) :=
  letI := σ.toAlgebra
  f.baseChange_toBaseChange l x

/-- Extend an isomorphism. -/
def Equiv.map (e : X.Equiv Y) : (X.map σ).Equiv (Y.map σ) :=
  letI := σ.toAlgebra
  e.baseChange l

@[simp] theorem Equiv.map_toMap (e : X.Equiv Y) (x : X) :
    e.map σ (X.toMap σ x) = Y.toMap σ (e x) :=
  Hom.map_toMap σ e.toHom x

theorem Iso.map : X.Iso Y → (X.map σ).Iso (Y.map σ)
  | ⟨e⟩ => ⟨e.map σ⟩

variable {σ} {W : WD l G} (i : X →ₛₗ[σ] W)
  (hi : ∀ g x, i (X.r.ρ g x) = W.r.ρ g (i x))
  (hN : ∀ x, i (X.N x) = W.N (i x))

include hi hN in
/-- Extend a semilinear intertwiner to a linear one. -/
def liftMap : (X.map σ).Hom W :=
  ⟨FRep.liftMap i hi, by
    let h := X.isBC_toMap σ
    have hc : h.lift i ∘ₗ (X.map σ).N = W.N ∘ₗ h.lift i :=
      h.ext fun x => by
        rw [LinearMap.comp_apply, LinearMap.comp_apply, N_toMap,
          IsBC.lift_apply, IsBC.lift_apply, hN]
    exact DFunLike.congr_fun hc⟩

@[simp] theorem liftMap_toMap (x : X) :
    liftMap i hi hN (X.toMap σ x) = i x :=
  (X.isBC_toMap σ).lift_apply i x

include hi hN in
/-- A base-change presentation specifies an isomorphism. -/
def equivMap (h : IsBC i) : (X.map σ).Equiv W :=
  ⟨FRep.equivMap i hi h, (liftMap i hi hN).map_N⟩

@[simp] theorem equivMap_toMap (h : IsBC i) (x : X) :
    equivMap i hi hN h (X.toMap σ x) = i x :=
  (X.isBC_toMap σ).compare_apply h x

include hi hN in
theorem iso_map_of_isBC (h : IsBC i) : (X.map σ).Iso W :=
  ⟨equivMap i hi hN h⟩

end RingHom

section Towers

theorem map_id : (X.map (RingHom.id k)).Iso X :=
  iso_map_of_isBC LinearMap.id (fun _ _ => rfl) (fun _ => rfl) .id

theorem map_map (σ : k →+* l) (τ : l →+* m) :
    ((X.map σ).map τ).Iso (X.map (τ.comp σ)) := by
  have : RingHomCompTriple σ τ (τ.comp σ) := ⟨rfl⟩
  exact (iso_map_of_isBC (((X.map σ).toMap τ).comp (X.toMap σ))
    (by simp) (by simp) (((X.map σ).isBC_toMap τ).comp (X.isBC_toMap σ))).symm

theorem baseChange_self : (X.baseChange k).Iso X := by
  rw [← map_algebraMap]
  exact X.map_id

variable (l m) [Algebra k l]

/-- Canonical comparison, convenient where `map_algebraMap` does not suffice. -/
def mapAlgebraMapEquiv :
    (X.map (algebraMap k l)).Equiv (X.baseChange l) :=
  equivMap _ (fun g x => (X.ρ_toBaseChange l g x).symm) (by simp)
    (X.isBC_toBaseChange l)

@[simp] theorem mapAlgebraMapEquiv_toMap (x : X) :
    X.mapAlgebraMapEquiv l (X.toMap (algebraMap k l) x) = X.toBaseChange l x :=
  equivMap_toMap ..

theorem baseChange_baseChange [Algebra l m] [Algebra k m] [IsScalarTower k l m] :
    ((X.baseChange l).baseChange m).Iso (X.baseChange m) := by
  simpa only [← IsScalarTower.algebraMap_eq k l m, map_algebraMap] using
    X.map_map (algebraMap k l) (algebraMap l m)

end Towers

section Functor

theorem Hom.ext_baseChange {X : WD k G} [Algebra k l] {W : WD l G}
    {f g : (X.baseChange l).Hom W}
    (h : ∀ x, f (X.toBaseChange l x) = g (X.toBaseChange l x)) : f = g :=
  Hom.r_injective (FRep.Hom.ext_baseChange h)

theorem Hom.ext_map {X : WD k G} {σ : k →+* l} {W : WD l G}
    {f g : (X.map σ).Hom W} (h : ∀ x, f (X.toMap σ x) = g (X.toMap σ x)) : f = g :=
  Hom.r_injective (FRep.Hom.ext_map h)

variable {X Y Z}

section
variable (l) [Algebra k l]

theorem Hom.baseChange_id (X : WD k G) :
    Hom.baseChange (X := X) (Y := X) l (.id _) = .id _ :=
  Hom.r_injective (FRep.Hom.baseChange_id l X.r)

theorem Hom.baseChange_comp (g : Y.Hom Z) (f : X.Hom Y) :
    Hom.baseChange l (g.comp f) = (g.baseChange l).comp (f.baseChange l) :=
  Hom.r_injective (FRep.Hom.baseChange_comp l g.r f.r)

end

variable (σ : k →+* l)

theorem Hom.map_id (X : WD k G) :
    Hom.map (X := X) (Y := X) σ (.id _) = .id _ :=
  letI := σ.toAlgebra
  Hom.baseChange_id l X

theorem Hom.map_comp (g : Y.Hom Z) (f : X.Hom Y) :
    Hom.map σ (g.comp f) = (g.map σ).comp (f.map σ) :=
  letI := σ.toAlgebra
  Hom.baseChange_comp l g f

end Functor

end OAI.NumberTheory.Langlands.WD
