module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Flat
public import Mathlib.Topology.Algebra.Group.Matrix

/-! Conjugate coefficients. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FrameRep
open scoped ComplexConjugate

variable {ι ν : Type} [Fintype ι] [Fintype ν] [DecidableEq ι] [DecidableEq ν]
  {G : Type} [Group G] [TopologicalSpace G]

def mirrorGL : FrameGL ι →ₜ* FrameGL ι where
  toMonoidHom := Matrix.GeneralLinearGroup.map (starRingEnd ℂ)
  continuous_toFun := Continuous.generalLinearGroup_map Complex.continuous_conj

def mirror (ρ : FrameRep G ι) : FrameRep G ι := mirrorGL.comp ρ

def Mirrors (ρ σ : FrameRep G ι) : Prop :=
  ∀ g i j, (σ g).val i j = conj ((ρ g).val i j)

theorem mirrors_mirror (ρ : FrameRep G ι) : ρ.Mirrors ρ.mirror := fun _ _ _ => rfl

theorem Mirrors.symm {ρ σ : FrameRep G ι} (h : ρ.Mirrors σ) : σ.Mirrors ρ :=
  fun _ _ _ => by rw [h]; simp

theorem Intertwines.mirror {ρ : FrameRep G ι} {σ : FrameRep G ν} {m} (h : ρ.Intertwines σ m) :
    ρ.mirror.Intertwines σ.mirror (m.map (starRingEnd ℂ)) := by
  intro g
  ext i j
  simp only [Matrix.mul_apply, mirrors_mirror _ g, Matrix.map_apply, ← map_mul, ← map_sum]
  exact congrArg (fun M => conj (M i j)) (h g)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FrameRep
