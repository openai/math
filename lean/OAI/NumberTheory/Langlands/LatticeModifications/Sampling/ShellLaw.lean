module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Shell
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.FieldOver.Field
public import OAI.AlgebraicGeometry.Langlands.Berk.CurveDefs
public import OAI.AlgebraicGeometry.Langlands.AffinoidDomains
public import OAI.AlgebraicGeometry.Langlands.DimDefs

/-! # Shell law for curves -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands
open Berk Wall

variable {r : ℕ} {K : Type} [NontriviallyNormedField K]
  [IsUltrametricDist K] [CompleteSpace K]

structure Shell.Curve (S : Shell r K) (v : Node r K → ℝ) : Prop where
  bounded : ∃ B, ∀ x, S.Has x → |v x| ≤ B
  curve {A : Type} [NormedCommRing A] [NormedAlgebra K A]
      [IsUltrametricDist A] [CompleteSpace A] [Affinoid K A] [Nontrivial A]
      (y : Vec r A) (t : A)
      (h : ∀ z : A →ₐ[K] K, S.Has ⟨z ∘ y,z t⟩)
      (ha : IsCurve A) :
    WPSHOn (inner K A) fun z => -v ⟨z ∘ y,z t⟩

class ShellLaw : Prop where
  supplies {G : Ground} (F : FieldOver G) (r : ℕ) (hr : 0 < r)
      (ε : ℝ) (hε : 0 < ε) :
    ∃ ratio > 1, ∀ S : Shell r F.K, S.Good → S.Supplies ε ratio S.Curve

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
