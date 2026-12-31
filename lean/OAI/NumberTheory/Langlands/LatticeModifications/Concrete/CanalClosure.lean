module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Rig
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingWall
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.CrossingTurn
import OAI.NumberTheory.Langlands.LatticeModifications.CrystallineClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Color
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Buckle.ClutchProof

import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ReelBaseClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.DarkProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedBaseClosure

import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.LiftWall
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.LiftTurn
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.GatherProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.ClearProof
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Quench
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Lifeguard
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.EaselProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PlainClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.HomeClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PalmClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.TunnelClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.SmithClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.LatticeModifications.J.Proof
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.AG.Concrete.Closure
import OAI.NumberTheory.Langlands.AG.NearClosure
import OAI.NumberTheory.Langlands.AG.HeightTransport

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Concrete

open Wall Canal
open AG Lamp
open scoped AG.Concrete

variable (R : Roster) [Subsingleton R.I]

@[scoped instance 100]
theorem canalDark : DarkAPI R := by
  exact darkAPI R

theorem canalFull :
    (ClearSky R ∧ Wallways R ∧ Wheelways R) ∧
    (∀ {S : Wall.Shape R} {A : Ordnance S}, A.Body → Probed A) := by
  have := chowField R.k R.p
  have := courtyard R.k
  have := sageExchange R
  have := smithAPI R
  have := vNearAPI R.k
  have := lampHomeAPI R
  have := HomeAPI.scan (R := R)
  have := HomeAPI.plateau (R := R)
  have : R.Valid := J.haveValid.valid ..
  have := Buckle.clutch R
  have := colorAPI R
  have := screenAPI R
  have : ClearSky R := clearSky
  have : ∀ S : Wall.Shape R, Clamber S := by
    intro S
    constructor
    intro _ _ _ x
    exact S.climb _ x
  have := gather R
  have := quenched R (fun d => VHeight.regular_ofDivR d)
  exact ⟨⟨clearSky,wallways R,wheelways R plainValid⟩, fun b => probed b⟩

theorem canalAssembly : ClearSky R ∧ Wallways R ∧ Wheelways R :=
  (canalFull R).1

theorem canalProbed {R : Roster} [Subsingleton R.I] {S : Wall.Shape R} {A : Ordnance S} (b : A.Body) : Probed A :=
  (canalFull R).2 b

@[scoped instance 100]
theorem canalWall : Wallways R := (canalAssembly R).2.1

@[scoped instance 100]
theorem canalWheel : Wheelways R := (canalAssembly R).2.2

end OAI.NumberTheory.Langlands.LatticeModifications.Concrete
