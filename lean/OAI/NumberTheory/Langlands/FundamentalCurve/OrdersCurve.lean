module

public import OAI.NumberTheory.Langlands.OrdersMarks
public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground.DivPull
public import OAI.NumberTheory.Langlands.FundamentalCurve.Game.Marks

/-!
# The systems of orders on the curve

The power orders are precisely those of "Deleting the supports": one ideal per
unary leg and per pair of legs, pulled back from a marking on the curve
(resp. the square); fractions are on patch opens; product means sheaf image.
Unary supports are allowed to be arbitrary compacts (finite unions of compact
orbits are cofinal).
-/

@[expose] public section

noncomputable section

open CategoryTheory OAI.NumberTheory.Langlands.HeckeLFunctions
open scoped CompactlySupported

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open Sites Context

namespace Sites.Frame

variable {k : Type} [CommRing k]
variable {Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z] [Group Z]

/-- The markings on a power. -/
def powerMarking (F : Frame k Z) (sep : Bool)
    (M : Marks Y (F.stage sep (free Z 1))) (N : Marks Z (F.stage sep (free Z 2)))
    (P : Permission Z) : P.Marking Y (F.stage sep P.ctx)
  | .unary i => M.restrict (F.sub sep (coord _ i).toOne)
  | .graph p => N.restrict (F.sub sep (pair (coord _ p.i) (coord _ p.j)))

/-- Orders on a power. -/
abbrev powerOrders (F : Frame k Z) (sep : Bool)
    (M : Marks Y (F.stage sep (free Z 1))) (N : Marks Z (F.stage sep (free Z 2)))
    (P : Permission Z) : Orders (F.stage sep P.ctx) (P.Dvs Y) :=
  (F.powerMarking sep M N P).orders

end Sites.Frame

namespace Game

variable {k : Type} [Field k] {G : Ground} (g : Game G k) {A : Arena G}

/-- Unary orders on X. -/
abbrev xOrders (s : Scores A g.R) : Orders (g.stack (free G.Z 1)) C_c(G.Pt, ℝ) :=
  (g.single s).orders

/-- Unary orders on Y (`sep=false`) or on the curve (`sep=true`). -/
abbrev yOrders (res : Bool) (s : Scores A g.R) (sep : Bool) :
    Orders ((g.curve res).stage sep (free G.Z 1)) C_c(G.Pt, ℝ) :=
  (g.line res s sep).orders

/-- The markings on a power of Y or the curve. -/
abbrev powerMarking (res : Bool) (s : Scores A g.R) (sep : Bool) (P : Permission G.Z) :
    P.Marking G.Pt ((g.curve res).stage sep P.ctx) :=
  (g.curve res).powerMarking sep (g.line res s sep) (g.plane res sep) P

/-- Orders on a power of Y or the curve. -/
abbrev powerOrders (res : Bool) (s : Scores A g.R) (sep : Bool) (P : Permission G.Z) :
    Orders ((g.curve res).stage sep P.ctx) (P.Dvs G.Pt) :=
  (g.powerMarking res s sep P).orders

end Game

end OAI.NumberTheory.Langlands.FundamentalCurve
