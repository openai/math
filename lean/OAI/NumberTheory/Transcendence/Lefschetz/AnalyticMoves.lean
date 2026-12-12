module

public import OAI.NumberTheory.Transcendence.Lefschetz.Move
public import OAI.NumberTheory.Transcendence.Geo.An.Basic
public import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic

/-! # Local moves for SNC pairs -/

public section

open AlgebraicGeometry CategoryTheory OAI.NumberTheory.Transcendence.Betti

namespace OAI.NumberTheory.Transcendence.Betti

class AnalyticMoves : Prop where
  canMove {X S : Scheme.{0}} {f : X ⟶ S}
      {ι : Type} {D : ι → X.IdealSheafData} {x : X.pt ℂ}
      (h : f.SNCAt x.support D) (P : (ι → Prop) → Prop) :
      CanMove f.pt {y | P (fun i ↦ y.support ∈ (D i).support)} x

end OAI.NumberTheory.Transcendence.Betti

namespace AlgebraicGeometry.Scheme.Hom

variable [AnalyticMoves] {X S : Scheme.{0}} {f : X ⟶ S}
  {ι : Type} {D : ι → X.IdealSheafData} {x : X.pt ℂ}

lemma SNCAt.canMove (h : f.SNCAt x.support D) (P : (ι → Prop) → Prop) :
    CanMove f.pt {y | P (fun i ↦ y.support ∈ (D i).support)} x :=
  AnalyticMoves.canMove h P

lemma SmoothAt.canMove (h : f.SmoothAt x.support) : CanMove f.pt ∅ x := by
  have hn : f.SNCAt x.support (Empty.elim : Empty → X.IdealSheafData) :=
    sncAt_empty.mpr h
  exact hn.canMove (fun _ ↦ False)

end AlgebraicGeometry.Scheme.Hom
