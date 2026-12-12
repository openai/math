module

public import OAI.NumberTheory.Transcendence.MumfordTate.M.ExactFort
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Disk
public import OAI.NumberTheory.Transcendence.MumfordTate.M.RHResidue

/-!
# Native host criterion
-/

@[expose] public section
noncomputable section

open Matrix Polynomial Filter
open scoped Topology

namespace OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis

open Curves RH

namespace Fort

variable {B : L.Base} (D : Fort B)

abbrev matrix := D.S.matrix D.e

structure NativeFacts : Prop where
  travels : D.native.Travels
  runs : D.native.Runs (finiteConn _ D.matrix)
  canonical : Canonical D.S.base D.matrix
  regular : Regular (finiteConn D.S.base D.matrix)

end Fort

class Native : Prop where
  facts {B : L.Base} {D : Fort B} : D.Ok → D.NativeFacts

end OAI.NumberTheory.Transcendence.MumfordTate.M.Trellis
