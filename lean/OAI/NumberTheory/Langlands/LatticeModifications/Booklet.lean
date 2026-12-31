module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Wavy

/-! # Slices for recovering bounds in an ultralimit -/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

/-- A depth from the value group. -/
def VG (K : Type*) [SeminormedAddCommGroup K] (s : ℝ) : Prop :=
  ∃ x : K, ‖x‖ = Real.exp (-s)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene

open AlgebraicGeometry.Langlands

open Berk Sampling Set Filter Topology

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} (C : Scene S F)

/-- There is an overconvergent polydisk parametric slice
mapping densely into the set, with the proposed barrier continuous on it. -/
def Booklet (B : Set C.Strings) (V : C.Strings → ℝ) : Prop :=
  ∃ (ι : Type) (_ : Fintype ι) (x : C.FlatArc (TateAlg ι F.K)) (a : F.K),
    0 < ‖a‖ ∧ ‖a‖ < 1 ∧
    let D : Set (Berk (TateAlg ι F.K)) := {z | ∀ j, z (TateAlg.X j) ≤ ‖a‖}
    (∀ z, pt z ∈ D → x.strings z ∈ B) ∧
    (∀ y ∈ B, ∀ t, ∃ z, pt z ∈ D ∧ y ∈ C.ball (x.strings z) t) ∧
    (∃ f : Berk (TateAlg ι F.K) → ℝ,
        ContinuousOn f D ∧ ∀ z, pt z ∈ D → f (pt z) = V (x.strings z))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene
