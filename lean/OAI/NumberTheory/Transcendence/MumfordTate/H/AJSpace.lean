module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJH1
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.Algebra.Module.Torsion.Basic
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.Basic.Complex.Basic

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Function ContinuousH1
open scoped TensorProduct nonZeroDivisors

/-- Ingredients for intermediate Jacobian. -/
structure ArchSpace where
  M : Type
  D : Type
  [addGroupM : AddCommGroup M]
  [addGroupD : AddCommGroup D]
  [moduleD : Module ℂ D]
  j : M →+ D
  F : Submodule ℂ D

attribute [instance] ArchSpace.addGroupM ArchSpace.addGroupD ArchSpace.moduleD

namespace ArchSpace

variable (B V : ArchSpace)

/-- Intermediate Jacobian group. -/
abbrev J := B.D ⧸ (B.F.toAddSubgroup ⊔ B.j.range)

/-- Class in the intermediate Jacobian. -/
def cl : B.D →+ B.J := QuotientAddGroup.mk' _

/-- A solution for archimedean Abel–Jacobi. -/
def Sol (i : B.D →ₗ[ℂ] V.D) (u : V.M) (z : B.J) : Prop :=
  ∃ b, B.cl b = z ∧ V.j u - i b ∈ V.F

end ArchSpace

scoped instance (priority := low) factPrime (p : Nat.Primes) : Fact (Nat.Prime p) := ⟨p.2⟩

/-- Ingredients for étale Abel–Jacobi. Use `M` for integral lifts, `Λ`
for the free quotient (the actual coefficients for continuous H¹). -/
structure EtSpace (Γ : Type) [Group Γ] (p : Nat.Primes) where
  M : Type 1
  [addGroup : AddCommGroup M]
  [moduleM : Module ℤ_[p] M]
  ρ : Representation ℤ_[p] Γ M

attribute [instance] EtSpace.addGroup EtSpace.moduleM

variable {Γ Γ' : Type} [Group Γ] [Group Γ'] {p : Nat.Primes}

namespace EtSpace

variable (B V : EtSpace Γ p)

/-- Quotient by torsion. -/
abbrev Λ := B.M ⧸ Submodule.torsion ℤ_[p] B.M

/-- Quotient map. -/
def q : B.M →ₗ[ℤ_[p]] B.Λ := Submodule.mkQ _

lemma q_surjective : Surjective B.q := Submodule.mkQ_surjective _

/-- Induced map on torsion-free quotients. -/
def qmap (V : EtSpace Γ' p) (f : B.M →ₗ[ℤ_[p]] V.M) : B.Λ →ₗ[ℤ_[p]] V.Λ :=
  Submodule.mapQ _ _ f (by
    rintro x ⟨a, hx⟩
    exact ⟨a, show (a : ℤ_[p]) • f x = 0 by rw [← map_smul, show (a : ℤ_[p]) • x = 0 from hx,
      map_zero]⟩)

lemma qmap_q (V : EtSpace Γ' p) (f : B.M →ₗ[ℤ_[p]] V.M) (x) :
    B.qmap V f (B.q x) = V.q (f x) := rfl

/-- Representation on torsion-free quotient. -/
def ρΛ : Representation ℤ_[p] Γ B.Λ where
  toFun g := B.qmap B (B.ρ g)
  map_one' := LinearMap.ext <| B.q_surjective.forall.mpr fun x => by
    rw [qmap_q, map_one, Module.End.one_apply, Module.End.one_apply]
  map_mul' g h := LinearMap.ext <| B.q_surjective.forall.mpr fun x => by
    rw [qmap_q, Module.End.mul_apply, qmap_q, qmap_q, map_mul, Module.End.mul_apply]

lemma ρΛ_q (g x) : B.ρΛ g (B.q x) = B.q (B.ρ g x) := rfl

section
variable [TopologicalSpace Γ]

/-- Target for étale Abel–Jacobi. -/
abbrev H1 := ContinuousH1 B.ρΛ

/-- A solution for étale Abel–Jacobi. -/
def Sol (i : B.M →ₗ[ℤ_[p]] V.M) (u : V.M) (y : B.H1) : Prop :=
  ∃ d : Γ → B.M, (∀ g, i (d g) = V.ρ g u - u) ∧
    ∃ h, ContinuousH1.mk B.ρΛ ⟨fun g => B.q (d g), h⟩ = y

end

/-- Rational representation space. -/
abbrev Q := ℚ_[p] ⊗[ℤ_[p]] B.M

/-- Rational representation. -/
def ρQ : Representation ℚ_[p] Γ B.Q where
  toFun g := (B.ρ g).baseChange ℚ_[p]
  map_one' := by rw [map_one, LinearMap.baseChange_one]
  map_mul' g h := by rw [map_mul, LinearMap.baseChange_mul]

lemma mem_torsion (x : B.M) :
    x ∈ Submodule.torsion ℤ_[p] B.M ↔ (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x = 0 := by
  simpa only [map_zero, smul_zero] using!
    (IsLocalizedModule.eq_iff_exists ℤ_[p]⁰ (TensorProduct.mk ℤ_[p] ℚ_[p] B.M 1)
      (x₁ := x) (x₂ := 0)).symm

/-- Inclusion in the rational space. -/
def toQ : B.Λ →ₗ[ℤ_[p]] B.Q :=
  Submodule.liftQ _ (TensorProduct.mk _ _ _ 1) fun x => (B.mem_torsion x).mp

lemma toQ_q (x) : B.toQ (B.q x) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x := rfl

lemma toQ_comm (g x) : B.toQ (B.ρΛ g x) = B.ρQ g (B.toQ x) := by
  obtain ⟨x, rfl⟩ := B.q_surjective x
  rw [ρΛ_q, toQ_q, toQ_q]
  exact (LinearMap.baseChange_tmul ..).symm

variable [TopologicalSpace Γ]

def toQMap : ActionMap B.ρΛ B.ρQ (algebraMap ℤ_[p] ℚ_[p]) where
  φ := .id _
  L := { B.toQ.toAddMonoidHom with
    map_smul' := fun c x => (B.toQ.map_smul c x).trans (IsScalarTower.algebraMap_smul _ _ _).symm }
  continuous_φ := continuous_id
  continuous_σ := Isometry.continuous (Isometry.of_dist_eq fun _ _ => rfl)
  comm := B.toQ_comm

/-- Target for rational étale Abel–Jacobi. -/
abbrev H1Q := ContinuousH1 B.ρQ

/-- Coefficient change map to rational H¹. -/
def toH1Q : B.H1 →ₗ[ℤ_[p]] B.H1Q :=
  { B.toQMap.map.toAddMonoidHom with
    map_smul' := fun c x => (B.toQMap.map.map_smulₛₗ c x).trans (IsScalarTower.algebraMap_smul ..) }

/-- Finiteness of coefficients and continuity of Galois action on them.
Both integral modulo torsion and rational. -/
structure Good : Prop where
  finite : Module.Finite ℤ_[p] B.Λ
  continuous : ContinuousOrbits B.ρΛ
  continuousQ : ContinuousOrbits B.ρQ

end EtSpace

/-- Spaces considered by the systems lemma. -/
structure Space (Γ : Type) [Group Γ] where
  arch : ArchSpace
  et (p : Nat.Primes) : EtSpace Γ p
  toEt (p : Nat.Primes) : arch.M →+ (et p).M

namespace Space

/-- An inclusion. -/
structure Map (B V : Space Γ) where
  m : B.arch.M →+ V.arch.M
  d : B.arch.D →ₗ[ℂ] V.arch.D
  e (p : Nat.Primes) : (B.et p).M →ₗ[ℤ_[p]] (V.et p).M
  d_inj : Injective d
  d_j (x) : d (B.arch.j x) = V.arch.j (m x)
  e_toEt (p x) : e p (B.toEt p x) = V.toEt p (m x)
  e_comm (p g x) : e p ((B.et p).ρ g x) = (V.et p).ρ g (e p x)

variable [TopologicalSpace Γ]

/-- Product of étale targets. -/
abbrev H1 (B : Space Γ) := ∀ p, (B.et p).H1

def Map.Lift {B V : Space Γ} (i : B.Map V) (u : V.arch.M) (y : B.H1) : Prop :=
  ∀ p, (B.et p).Sol (V.et p) (i.e p) (V.toEt p u) (y p)

/-- Scalar extension of the p-projection. -/
def tensorProj {B : Space Γ} (M : Submodule ℤ B.H1) (p : Nat.Primes) :
    ℤ_[p] ⊗[ℤ] M →ₗ[ℤ_[p]] (B.et p).H1 :=
  ((LinearMap.proj p).comp M.subtype).liftBaseChange _

/-- The vanishing comparison and finite-generation property used for AJ. -/
structure Solver (P : Space Γ → Prop) (B : Space Γ) : Prop where
  solve (V : Space Γ) (hV : P V) (i : B.Map V) (u : V.arch.M) (y : B.H1) (hy : i.Lift u y) :
    (∃ z, B.arch.Sol V.arch i.d u z) ∧
      (∀ z, B.arch.Sol V.arch i.d u z → (z = 0 ↔ y = 0))
  subgroup (M : Submodule ℤ B.H1)
      (h : ∀ y ∈ M, ∃ V, P V ∧ ∃ (i : B.Map V) (u : V.arch.M), i.Lift u y) :
    Module.Finite ℤ M ∧ ∀ p, Injective (tensorProj M p)

lemma Solver.mono {P Q : Space Γ → Prop} {B : Space Γ} (hB : Solver Q B)
    (h : ∀ V, P V → Q V) : Solver P B where
  solve V hV := hB.solve V (h V hV)
  subgroup M m := hB.subgroup M fun y hy => by
    obtain ⟨V, hV, hv⟩ := m y hy
    exact ⟨V, h V hV, hv⟩

end Space

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
