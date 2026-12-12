module

public import OAI.NumberTheory.Transcendence.MumfordTate.K.GeometricDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.K.Subcategories
public import OAI.NumberTheory.Transcendence.MumfordTate.K.Levels
public import OAI.NumberTheory.Transcendence.MumfordTate.G.ArchTheorem
import OAI.NumberTheory.Transcendence.Groups.RSys.PolarRed

/-! # Assembly: structure theorem -/

public section

namespace OAI.NumberTheory.Transcendence.Groups.RSys

theorem KStructureTheory.assemblyStep [GradeTheory.{0}] [IntersectionTheory.{0}]
    [StructureTheory] [Chevalley] :
    KStructureTheory where
  results hp := {
    interpretation := hp.interpretation
    intersection := hp.hasIntersection
    grade := hp.grade
    polynomiality := Pred.FreeAbovePure.polynomiality
      (hp.toWeighted.freeAbovePure hp.toGenericCategory)
      hp.hasIntersection hp.grade.pure_part
    levels := hp.toWeighted.levels hp.toGenericCategory
  }

end OAI.NumberTheory.Transcendence.Groups.RSys

namespace OAI.NumberTheory.Transcendence.MumfordTate.K

open Groups Groups.RSys

theorem GeometricTheory.assemblyStep [ArchTheorem] [StructureTheory] :
    GeometricTheory where
  category := {
    toTensorClosed := (archRule qbar).closed
    weights _ _ _ _ hx := (ArchTheorem.comparison le_rfl hx).weights
    reductive_pure _ _ _ _ _ hx hw :=
      ((ArchTheorem.comparison le_rfl hx).polarizable hw).reductive
    comparison _ _ _ _ hx := (ArchTheorem.comparison le_rfl hx).hComparison
  }

theorem StructureTheorem.assemblyStep [GeometricTheory] [KStructureTheory] :
    StructureTheorem :=
  ⟨KStructureTheory.results GeometricTheory.category⟩

end OAI.NumberTheory.Transcendence.MumfordTate.K
