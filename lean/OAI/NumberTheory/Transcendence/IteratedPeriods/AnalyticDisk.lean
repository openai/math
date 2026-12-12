module

public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.FDeriv.Analytic
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.RingTheory.Kaehler.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.RingTangentDefs

/-!
# Analytic disks through affine complex points

The velocity of a disk is a tangent derivation at the central point.
It evaluates Kähler differentials through their universal property.
-/

@[expose] public section
noncomputable section
open Set Filter Topology KaehlerDifferential

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

variable {K : Type*} [Field K] [Algebra K ℂ]
  {A B : Type*} [CommRing A] [Algebra K A] [CommRing B] [Algebra K B]

abbrev AffineComplexPoint (K : Type*) [Field K] [Algebra K ℂ] (A : Type*) [CommRing A] [Algebra K A] := A →ₐ[K] ℂ
abbrev PointTangent (x : AffineComplexPoint K A) := (algebraMap K A).Tangent x.toRingHom

def contractTangent (x : AffineComplexPoint K A) (v : PointTangent x) : Ω[A⁄K] →ₛₗ[x.toRingHom] ℂ :=
  letI := x.toRingHom.toAlgebra
  let f := (RingHom.Tangent.derivationEquiv K A ℂ v).liftKaehlerDifferential
  { toFun := f
    map_add' := map_add f
    map_smul' := map_smul f }

lemma contractTangent_D (x : AffineComplexPoint K A) (v : PointTangent x) (a : A) :
    contractTangent x v (D K A a) = v a := by
  let := x.toRingHom.toAlgebra
  exact (RingHom.Tangent.derivationEquiv K A ℂ v).liftKaehlerDifferential_comp_D a

structure AnalyticDisk (K : Type*) [Field K] [Algebra K ℂ] (A : Type*) [CommRing A] [Algebra K A] where
  point : ℂ → AffineComplexPoint K A
  analytic : ∀ a, AnalyticAt ℂ (fun z => point z a) 0

def AnalyticDisk.map (γ : AnalyticDisk K B) (f : A →ₐ[K] B) : AnalyticDisk K A :=
  ⟨fun z => (γ.point z).comp f, fun a => γ.analytic (f a)⟩

namespace AnalyticDisk
variable (γ : AnalyticDisk K A)

def velocity : PointTangent (γ.point 0) :=
  .mk (fun a => deriv (fun z => γ.point z a) 0)
    (fun a b => by
      simp only [map_add]
      exact ((γ.analytic a).differentiableAt.hasDerivAt.add
        (γ.analytic b).differentiableAt.hasDerivAt).deriv)
    (fun a b => by
      simp only [map_mul]
      rw [((γ.analytic a).differentiableAt.hasDerivAt.fun_mul
        (γ.analytic b).differentiableAt.hasDerivAt).deriv, add_comm, mul_comm _ (γ.point 0 b)]
      rfl)
    (fun _ => by simp only [AlgHom.commutes, deriv_const'])

theorem hasDerivAt_velocity (a) : HasDerivAt (fun z => γ.point z a) (γ.velocity a) 0 :=
  (γ.analytic a).differentiableAt.hasDerivAt

abbrev contractDifferential : Ω[A⁄K] →ₛₗ[(γ.point 0).toRingHom] ℂ :=
  contractTangent _ γ.velocity

theorem contractDifferential_D (a) : γ.contractDifferential (D K A a) = γ.velocity a :=
  contractTangent_D _ _ _

theorem hasDerivAt_contractDifferential (a) : HasDerivAt (fun z => γ.point z a) (γ.contractDifferential (D K A a)) 0 := by
  rw [γ.contractDifferential_D]
  exact γ.hasDerivAt_velocity _

end AnalyticDisk

theorem AnalyticDisk.contractDifferential_map [Algebra A B] [IsScalarTower K A B] (γ : AnalyticDisk K B)
    {δ : AnalyticDisk K A}
    (eq : ∀ a, (fun z => δ.point z a) =ᶠ[𝓝 0] (fun z => γ.point z (algebraMap A B a)))
    (u : Ω[A⁄K]) :
    γ.contractDifferential (KaehlerDifferential.map K K A B u) = δ.contractDifferential u := by
  have : u ∈ Submodule.span A (range (D K A)) :=
    by rw [span_range_derivation]; trivial
  induction this using Submodule.span_induction with
  | mem u hu =>
    obtain ⟨a, rfl⟩ := hu
    rw [map_D, contractDifferential_D, contractDifferential_D]
    exact ((γ.hasDerivAt_velocity _).congr_of_eventuallyEq (eq a)).unique (δ.hasDerivAt_velocity _)
  | zero => exact (map_zero γ.contractDifferential).trans (map_zero δ.contractDifferential).symm
  | add _ _ _ _ h h' => rw [map_add, map_add, map_add, h, h']
  | smul a v _ h =>
    rw [map_smul, ← algebraMap_smul B a, LinearMap.map_smulₛₗ,
      LinearMap.map_smulₛₗ, h]
    exact congrArg (· • δ.contractDifferential v) (eq a).self_of_nhds.symm

/-- Horizontality in a marked space `T`, tested on analytic disks.
A lift of a test disk is allowed here if continuous at zero. -/
def IsHorizontalOnDisks {T n : Type*} [TopologicalSpace T] [Fintype n]
    (x : T → AffineComplexPoint K A) (C : T → Matrix n n ℂ) (ω : Matrix n n Ω[A⁄K]) : Prop :=
  ∀ (γ : AnalyticDisk K A) (t : ℂ → T), ContinuousAt t 0 →
    (∀ᶠ z in 𝓝 (0 : ℂ), x (t z) = γ.point z) →
    ∀ i j, HasDerivAt (fun z => C (t z) i j)
      (- ((ω.map γ.contractDifferential) * C (t 0)) i j) 0

end OAI.NumberTheory.Transcendence.IteratedPeriods
