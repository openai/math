module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.API
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Body
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Film.StokeActual
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Stoke.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScan
import OAI.NumberTheory.Langlands.AG.ChartedClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.CourtyardClosure
import OAI.NumberTheory.Langlands.AG.GD.PDClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureLand
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ShelterAPI.ComponentClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.PieceClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ActualClosure

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall

open AG

variable {R : Roster} {S : Shape R}

theorem Stoke.stageLaw {A : Ordnance S} (g : A.Armed) (body : A.Body) (X : A.Rig) :
    Stoke.StageLaw X := by
  have := screenAPI R
  have := scanAPI R
  have := chartDim R.k
  have := chowField R.k R.p
  have := Concrete.courtyard R.k
  have := GD.pdAPI R.k
  have := landAPI S
  have := ShelterAPI.proved S
  exact Stoke.stageLawProof g body

theorem Film.ActualBurn.burn {D : Setting R} {X : Film D S} {L : EPicR X.Y.gd} {B : Set R.I}
    (wind : ∀ U : Subgroup R.JAll, IsOpen (U : Set R.JAll) → Gust D U)
    (v : X.screen.Valid) (cy : Charted X.Y.space)
    (pass : X.ActualBurn L B) : X.Burn L B := by
  exact pass.burn_conditional (actualLaw S) (fewDays S) wind v (X.sun v cy).1

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
