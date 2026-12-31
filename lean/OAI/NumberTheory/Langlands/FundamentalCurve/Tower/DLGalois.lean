module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.OpenClassification.CompactCases
public import OAI.NumberTheory.Langlands.FundamentalCurve.GaloisAPI

/-!
# Products: splitting and Galois theory
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open WireSys Arith

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {I J : Type} [Finite I] [Finite J]
  {y : J} {X Y : B.R.N}

/-- Results dl:tower, dl:compact and dl:splitting for the products of a tower.
Read with DLStructure (including the stage description, base category axioms,
existence of interval-category models). -/
structure DLGalois (T : Tower B) (J : Type) [Finite J] : Prop extends T.GaloisLaws J where
  /-- Classification over invariants, splitting at Lie levels.
  See `OpenClassification.CompactCases`. -/
  classification (H : Subgroup (J → T.K)) (h : IsOpen (H : Set (J → T.K))) :
    T.OpenClassification H
  /-- Absolute splitting, wire form. -/
  split {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    {X} (p : (T.prod J).Label (X ⊗ₒ X) G) :
    (T.prod J).IsCocycle X p → (T.prod J).CanSplit X p
  /-- Absolute splitting, interval-category form. -/
  split_intervals {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [CompactSpace G] [T2Space G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G]
    (M : (T.prod J).Model) {X} (p : (ofCategory M.cat).Label (X ⊗ₒ X) G) :
    (ofCategory M.cat).IsCocycle X p → (ofCategory M.cat).CanSplit X p

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
