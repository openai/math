module

public import OAI.NumberTheory.Transcendence.Lefschetz.AnalyticMoves
public import OAI.NumberTheory.Transcendence.Lefschetz.An
public import OAI.NumberTheory.Transcendence.Lefschetz.Rigid
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
import OAI.NumberTheory.Transcendence.Geo.An.Separated
import OAI.NumberTheory.Transcendence.Geo.An.Eval

/-! # Geometric criteria for stiffness -/

public section

open AlgebraicGeometry CategoryTheory Set Topology OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Betti

/-- Combined interface for stiffness of geometric families. -/
class StiffGeometry : Prop extends StiffTopology, AnalyticMoves where
  proper {X S : Scheme.{0}} (f : X ⟶ S) [IsProper f] :
    IsProperMap (f.pt : X.pt ℂ → S.pt ℂ)

end OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.SFT

variable [StiffGeometry] {S : Scheme.{0}} {X Y : SFT S}
  {U : Type} [TopologicalSpace U]

lemma rigid_of_smoothAt (s : C(U, S.pt ℂ)) [IsProper X.π]
    (h : ∀ x : X.X.pt ℂ, X.π.pt x ∈ range s → X.π.SmoothAt x.support) :
    ((anOver S).obj X).Rigid s :=
  SpaceOver.rigid_of_move ((anOver S).obj X) (StiffGeometry.proper X.π) X.π.isSeparatedMap_pt
    (fun x hx ↦ (h x hx).canMove)

lemma rigid_of_smooth (s : C(U, S.pt ℂ)) [IsProper X.π] [Smooth X.π] :
    ((anOver S).obj X).Rigid s :=
  rigid_of_smoothAt s fun _ _ ↦ X.π.smoothAt _

/-- Rigidity of a relative SNC stratum (or union, as long as there is a
preimmersion realizing it). -/
lemma rigid_of_sncAt (s : C(U, S.pt ℂ)) [IsProper Y.π] (j : X ⟶ Y) [IsPreimmersion j.hom]
    {ι : Type} {D : ι → Y.X.IdealSheafData}
    (h : ∀ y : Y.X.pt ℂ, Y.π.pt y ∈ range s → Y.π.SNCAt y.support D)
    (P : (ι → Prop) → Prop)
    (hP : ∀ y, y ∈ range j.hom ↔ P (fun i ↦ y ∈ (D i).support)) :
    ((anOver S).obj X).Rigid s := by
  refine StiffTopology.rigid_of_embedding ((anOver S).map j) j.hom.isEmbedding_pt
    (StiffGeometry.proper Y.π) Y.π.isSeparatedMap_pt ?_
  intro y hy
  change CanMove Y.π.pt (range j.hom.pt) y
  have e : range (j.hom.pt (A := ℂ)) = {y | P (fun i ↦ y.support ∈ (D i).support)} := by
    rw [j.hom.range_pt_support]
    exact Set.ext fun y ↦ hP y.support
  rw [e]
  exact (h y hy).canMove P

end AlgebraicGeometry.SFT

namespace OAI.NumberTheory.Transcendence.Cell

variable [StiffGeometry] {S : Scheme.{0}} {U : Type} [TopologicalSpace U]
  (X : Cell (SFT S)) (s : C(U, S.pt ℂ))

lemma stiff_of_smoothAt
    (proper : ∀ i, IsProper (X.X i).π)
    (smooth : ∀ i (x : (X.X i).X.pt ℂ), (X.X i).π.pt x ∈ range s →
      (X.X i).π.SmoothAt x.support) :
    X.Stiff (SFT.anOver S) s :=
  stiff_of_rigid fun i ↦ SFT.rigid_of_smoothAt s (smooth i)

lemma stiff_of_smooth
    (proper : ∀ i, IsProper (X.X i).π)
    (smooth : ∀ i, Smooth (X.X i).π) :
    X.Stiff (SFT.anOver S) s :=
  stiff_of_rigid fun _ ↦ SFT.rigid_of_smooth s

end OAI.NumberTheory.Transcendence.Cell
