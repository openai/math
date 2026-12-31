module

public import OAI.NumberTheory.Langlands.LatticeModifications.Heart.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting
public import OAI.NumberTheory.Langlands.ULPlan.Sub

/-! # Casting a slit scalar to the step -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open scoped Ac

variable {I : Type} [Serre.Available.{0}]
    (U : UFrame I) (A : I → Heart) (r : ∀ i, PIT.Scalar (A i).C)

def beamCast : PIT.Scalar (Heart.step U A).C where
  app X := (Heart.plan U A).map X X fun i => (r i).app _
  natural := by
    refine fun f => (Heart.plan U A).natural (.id _) (.id _)
      (fun X => (Heart.plan U A).map X X fun i => (r i).app _) ?_ f
    intro X Y g
    erw [AF.id_map, ← ULPlan.map_seq, ← ULPlan.map_seq]
    exact (Heart.plan U A).map_congr _ _ fun i => (r i).natural _

lemma range_beamCast (X : (Heart.step U A).C) :
    ((beamCast U A r).app X).range =
      (Heart.plan U A).sub X (fun i => ((r i).app (X.rep i)).range) :=
  ((Heart.plan U A).sub_range X X _).symm

end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
