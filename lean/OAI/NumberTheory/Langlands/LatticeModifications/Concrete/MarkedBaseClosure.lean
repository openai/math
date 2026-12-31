module

public import OAI.NumberTheory.Langlands.AG.ChowConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.BranchGeometry
public import OAI.NumberTheory.Langlands.LatticeModifications.ClosedMarkerAPI.ClosedLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Cocompact
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedGrade
public import OAI.NumberTheory.Langlands.LatticeModifications.Inject
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkedLocal
public import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProper
public import OAI.NumberTheory.Langlands.LatticeModifications.PointMarkerAPI.PointLift
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Drape.Drape
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure
import OAI.NumberTheory.Langlands.LatticeModifications.FringeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedEarlyClosure
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureLang
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureExcision
import OAI.NumberTheory.Langlands.AG.ClosureAPI
import OAI.NumberTheory.Langlands.AG.Concrete.ClosureGeometry
import OAI.NumberTheory.Langlands.AG.Concrete.DescentClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.CoverProof
import OAI.NumberTheory.Langlands.LatticeModifications.MarkerProof
import OAI.NumberTheory.Langlands.LatticeModifications.MarkProper
import OAI.NumberTheory.Langlands.LatticeModifications.LoftOrientation
import OAI.NumberTheory.Langlands.LatticeModifications.Oriented
import OAI.NumberTheory.Langlands.LatticeModifications.Initial
import OAI.NumberTheory.Langlands.LatticeModifications.ClosedComplete
import OAI.NumberTheory.Langlands.LatticeModifications.Portal
import OAI.NumberTheory.Langlands.LatticeModifications.GradeProof
import OAI.NumberTheory.Langlands.LatticeModifications.DrapeProof
import OAI.NumberTheory.Langlands.LatticeModifications.Dome
import OAI.NumberTheory.Langlands.AG.BranchBasic
import OAI.NumberTheory.Langlands.AG.AffineDescent
import OAI.NumberTheory.Langlands.LatticeModifications.ReturnStrong
import OAI.NumberTheory.Langlands.LatticeModifications.OrientationLaws

/-! Marker geometry and orientation closure. -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete
open AG
open scoped AG.Concrete

variable (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p] [IsAlgClosed k]
    (n : ℕ) (E : Type) [Finite E]

@[scoped instance]
theorem activateMarkCover : MarkCover p k n E := by
  exact markCover

@[scoped instance]
theorem activateMarkProper : MarkProper p k n E := by
  have := chowField k p
  exact marked.markProper (chain.src_proper p k)

@[scoped instance]
theorem activateMarkerAPI : MarkerAPI p k n E := by
  have := chowField k p
  exact markerAPI (fun σ w l => (returnLeg.strong_orient ..).rep)

@[scoped instance]
theorem activateMarkerProper : MarkerProper p k n E := by
  have := chowField k p
  exact markerProper

@[scoped instance]
theorem activatePointMarkerAPI : PointMarkerAPI p k n E := by
  exact pointMarkerAPI

@[scoped instance]
theorem activateLocalMarkerAPI : LocalMarkerAPI p k n E := by
  exact localMarkerAPI

@[scoped instance]
theorem activateClosedMarkerAPI : ClosedMarkerAPI p k n E := by
  exact closedMarkerAPI

@[scoped instance]
theorem activateLoftLaw : uBranch.LoftLaw p k n E := by
  exact uBranch.loftLaw

@[scoped instance]
theorem activateMarkerOrientationLaws : MarkerOrientationLaws p k n E := by
  have := chowField k p
  exact markerOrientationLaws

@[scoped instance]
theorem activateMarkGrade : MarkGrade p k n E := by
  have := chowField k p
  exact markGrade ..

@[scoped instance]
theorem activateDrape : Drape p k n E := by
  have := chowField k p
  exact let _ := dome p k n E; drape ..

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
