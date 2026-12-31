module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad.Wire
public import OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Sight

/-!
# Padding expressions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad

open Combinatorics.Langlands

open ArithmeticIntersections Arith WireSys Set Filter Topology TimeGroup
open scoped Ac


variable {R : Arith} [R.NeutralTensor]
variable {A B : R.N} (p : Pad (R.ofN A) (R.ofN B))
variable {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}

def leaf {H : Type} [TopologicalSpace H] [MeasurableSpace H] :
    Leaf D A H → Leaf D B H
  | .fixed X => .fixed (p.pad X)
  | .jet Y h => .jet (p.pad Y) (p.member h)
  | .step g => .step g

def seed (e : SeedExpr D A) : SeedExpr D B := e.map p.leaf

variable [TopologicalSpace G] [MeasurableSpace G]

def expr (e : Expr D A) : Expr D B := e.map p.leaf

variable [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

theorem ext_seed (e : SeedExpr D A) : ext (p.seed e) = p.expr (ext e) := by
  rw [ext, seed, expr, ext, LatExpr.map_map, LatExpr.map_map]
  congr 1
  funext x
  cases x <;> rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Qualify.Pad
