module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Polygon
public import OAI.NumberTheory.Langlands.WeightMonodromy.Thread.Replica
public import OAI.NumberTheory.Langlands.SGBasic
public import OAI.NumberTheory.Langlands.LMS.LMSHeightBeam

/-!
# Concrete thermal input for an entropy geometry
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Thread

open Analysis.Langlands

open Bose EN

/-- Registers on finite labels via standard repetition. -/
def finiteReg : SGFun finiteKit.groupoid (Row.core Wires) :=
  replica.sg.seq reg

variable {K : Type} [Field K]

/-- Square anchor ray (negative times give an arbitrary value). -/
def Model.square {T : Thermal K} (M : Model T) (A : Row Wires) (t : ℝ) : M.sys A :=
  M.poly A (Body.square t)

/-- Bridge from concrete raw ports to an entropy geometry. -/
structure Input (T : Thermal K) (G : Geo finiteKit) where
  M : Model T
  beam : LMS.Beam finiteReg Square.area M.sys M.square G

end OAI.NumberTheory.Langlands.WeightMonodromy.Thread
