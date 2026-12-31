module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Table
public import OAI.NumberTheory.Langlands.LatticeModifications.FlumeClosure
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MatricesConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.PanelConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.IsoJetConcrete
public import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.MarkedConcrete
public import OAI.NumberTheory.Langlands.AG.ChartedClosure

import OAI.NumberTheory.Langlands.AG.Concrete.ConcreteClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.TableProof
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.ToastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Concrete.VaporClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ClosureScreen

/-!
# Concrete itemization
-/

set_option autoImplicit false
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire

open PressureRoots
open scoped AG.Concrete Concrete

public theorem itemized {R : Roster} {S : Shape R} {r : S.Rattle} {A : Ordnance S}
    {o : r.Spark A} {b : r.Bonfire o}
    {u : S.Panel → ℝ} {v : r.dst.Panel → ℝ} {V : ℝ} {ν : A.D.Trace}
    {col : ∀ X : A.Rig, b.f.On X.cell → Column X}
    (speed : b.f.Speed) (h : b.Listed u v V ν col) : b.Itemized u v V ν col := by
  have := screenAPI R
  exact itemize speed h

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Bonfire
