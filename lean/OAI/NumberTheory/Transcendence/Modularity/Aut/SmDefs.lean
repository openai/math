module

public import OAI.NumberTheory.Transcendence.Modularity.Aut.SmBasic
public import Mathlib.RepresentationTheory.Invariants
public import Mathlib.RepresentationTheory.Irreducible
public import Mathlib.RepresentationTheory.Semisimple
public import Mathlib.Topology.LocallyConstant.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Smooth representation conventions

Work directly with Mathlib's `Rep` and `Representation`. We use left representations.
`Rep.pull` is restriction along any group homomorphism (as `Rep.res`).
-/

@[expose] public section
noncomputable section

open Filter
open scoped Topology

namespace Rep

section

variable {R G H : Type*} [CommRing R] [Group G] [Group H]
  (π : Rep R G) (σ : Rep R G)

abbrev Hom' := π.ρ.IntertwiningMap σ.ρ
abbrev Equiv' := π.ρ.Equiv σ.ρ

/-- Isomorphic representations. -/
def IsEquiv : Prop := Nonempty (π.Equiv' σ)

/-- Restriction along a homomorphism. -/
abbrev pull (f : H →* G) : Rep R H := of (π.ρ.comp f)

/-- Restriction to a subgroup. -/
abbrev res' (K : Subgroup G) : Rep R K := π.pull K.subtype

lemma pull_ρ (f : H →* G) (h : H) : (π.pull f).ρ h = π.ρ (f h) := rfl
lemma res'_ρ (K : Subgroup G) (h : K) : (π.res' K).ρ h = π.ρ h := rfl

/-- Subgroup invariants. -/
def Fixed (K : Subgroup G) : Submodule R π := (π.res' K).ρ.invariants

lemma mem_Fixed {K : Subgroup G} {v : π} :
    v ∈ π.Fixed K ↔ ∀ g ∈ K, π.ρ g v = v := by
  constructor
  · exact fun h g hg => h ⟨g,hg⟩
  · exact fun h g => h _ g.2

lemma Fixed_anti {K L : Subgroup G} (h : K ≤ L) : π.Fixed L ≤ π.Fixed K :=
  fun _ hv => π.mem_Fixed.mpr fun g hg => π.mem_Fixed.mp hv g (h hg)

def twistRep (χ : G →* R) : Representation R G π where
  toFun g := χ g • π.ρ g
  map_one' := by simp
  map_mul' g h := by rw [map_mul, map_mul, smul_mul_assoc, mul_smul_comm, smul_smul]

abbrev twist (χ : G →* R) : Rep R G := of (π.twistRep χ)

lemma twist_ρ (χ : G →* R) (g : G) : (π.twist χ).ρ g = χ g • π.ρ g := rfl

variable [TopologicalSpace G]

def IsSmooth : Prop :=
  ∀ v : π, ∀ᶠ g in 𝓝 (1 : G), π.ρ g v = v

/-- Smooth plus finite-dimensional invariants under every open subgroup. -/
structure IsAdm : Prop where
  smooth : π.IsSmooth
  finite (K : Subgroup G) : IsOpen (K : Set G) → Module.Finite R (π.Fixed K)

end

section

variable {R G : Type*} [Field R] [Group G] (π : Rep R G)

def IsIrred : Prop := π.ρ.IsIrreducible

def IsSS : Prop := π.ρ.IsSemisimpleRepresentation

variable [TopologicalSpace G]

structure IsAI : Prop where
  adm : π.IsAdm
  irred : π.IsIrred

theorem IsAI.smooth {π : Rep R G} (h : π.IsAI) : π.IsSmooth := h.adm.smooth

end

section

variable {R G H : Type*} [Field R] [Group G] [Group H] [TopologicalSpace H]

/-- σ an admissible irreducible factor of π along i: σ-isotypical images span π.
Zero target allowed. -/
structure HasFactor (π : Rep R G) (i : H →* G) (σ : Rep R H) : Prop where
  ai : σ.IsAI
  span : (⨆ f : σ.Hom' (π.pull i), LinearMap.range f.toLinearMap) = ⊤

end

section

variable {R G H : Type} [Field R] [Group G] [Group H] [TopologicalSpace H]

/-- Arbitrary choice of a factor, if one exists. -/
def factor (π : Rep.{0} R G) (i : H →* G) : Rep.{0} R H :=
  letI : Nonempty (Rep.{0} R H) := ⟨π.pull i⟩
  Classical.epsilon (π.HasFactor i)

lemma hasFactor_factor {π : Rep.{0} R G} {i : H →* G}
    (h : ∃ σ : Rep.{0} R H, π.HasFactor i σ) :
    π.HasFactor i (π.factor i) :=
  letI : Nonempty (Rep.{0} R H) := ⟨π.pull i⟩
  Classical.epsilon_spec h

end

end Rep

namespace OAI.NumberTheory.Transcendence.Modularity

/-- A compact-open test representation with matrix model. -/
structure Test (R G : Type) [CommRing R] [Group G] [TopologicalSpace G] where
  H : Subgroup G
  co : H.IsCO
  n : ℕ
  ρ : H →* Matrix (Fin n) (Fin n) R
  lc : IsLocallyConstant ρ

namespace Test

variable {R S G : Type} [CommRing R] [Group G] [TopologicalSpace G]
  (t : Test R G)

abbrev IX := Fin t.n

def action : Representation R t.H (t.IX → R) :=
  Matrix.toLinAlgEquiv'.toAlgHom.toMonoidHom.comp t.ρ

abbrev rep : Rep R t.H := .of t.action

lemma rep_ρ_apply (g : t.H) (v : t.IX → R) :
    t.rep.ρ g v = (t.ρ g).mulVec v := rfl

abbrev Hom (π : Rep R G) :=
  t.rep.Hom' (π.res' t.H)

def mult (π : Rep R G) : ℕ := Module.finrank R (t.Hom π)

abbrev map [CommRing S] (f : R →+* S) : Test S G where
  H := t.H
  co := t.co
  n := t.n
  ρ := f.mapMatrix.toMonoidHom.comp t.ρ
  lc := t.lc.comp f.mapMatrix

abbrev ofChar {H : Subgroup G} (hH : H.IsCO) (χ : H →* R) (hc : IsLocallyConstant χ) :
    Test R G where
  H := H
  co := hH
  n := 1
  ρ := (Matrix.scalar _).toMonoidHom.comp χ
  lc := hc.comp (Matrix.scalar (Fin 1))

abbrev triv (R : Type) [CommRing R] {H : Subgroup G} (hH : H.IsCO) : Test R G :=
  ofChar hH 1 (.const _)

/-- Testing for simultaneous eigenvalues (or signs) on the image. -/
def Eigen (π : Rep R G) (s : Set (G × R)) : Submodule R (t.Hom π) where
  carrier := {f | ∀ z ∈ s, ∀ x, π.ρ z.1 (f x) = z.2 • f x}
  zero_mem' z _ x := by change π.ρ _ 0 = _ • (0 : π); simp
  add_mem' {f g} hf hg z hz x := by
    change π.ρ _ (f x + g x) = _ • (f x + g x)
    rw [map_add, hf z hz, hg z hz, smul_add]
  smul_mem' r f hf z hz x := by
    change π.ρ _ (r • f x) = _ • r • f x
    rw [map_smul, hf z hz, smul_comm]

end Test
end OAI.NumberTheory.Transcendence.Modularity
