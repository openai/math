module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid.Recipe
public import OAI.NumberTheory.Langlands.AG.GD.Tile
public import OAI.NumberTheory.Langlands.AG.MiniEtale

/-! Side facts to interpret the degree recipe. -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid

open Topology.Langlands
open _root_.CategoryTheory AG Space MeasureTheory

variable {R : Roster} [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChartChow R.k] [Good (pt R.k)]
  {S : Shape R} {D : Setting R} {O : Layer S} {X : Space R.k}


/-- Stage of dimension ≤ n. -/
structure Present (n : ℤ) (H : GD X) (f : X ⟶ O.sp) : Prop extends
    Cup.Stage O.spAct.gd H f where
  dim : DimLE X n

variable (C : Cadastre S) (r : Reading D O)

structure Display.Rooted {f : X ⟶ O.sp} (t : Display f) (b : Badge S (baseAlg R.k)) : Prop where
  stab : IsCO b.stabilizer
  vol : 0 < R.Haar.real b.stabilizer
  event : IsClopen (t.event r b)
  calibrated : ∃! c, C t.raw b c
  nonzero {c} : C t.raw b c → c ≠ 0
  proportional {c} : C t.raw b c → ∀ z : ECy X (S.overhead O.level),
    ∃! q : ℚ, ECy.push t.proj z = q • ECy.pull t.toRaw c

structure Display.Visible {f : X ⟶ O.sp} (t : Display f) : Prop where
  thinA : Cup.Thin (S.gd O.level) (S.overhead O.level) t.raw
  thinB : Cup.Thin O.spAct.gd (S.overhead O.level) t.sp
  irredA : IrreducibleSpace t.A.Pt
  irredB : IrreducibleSpace t.B.Pt
  topA : ∃ x : t.A.Pt, HasDim x (S.overhead O.level)
  topB : ∃ x : t.B.Pt, HasDim x (S.overhead O.level)
  topX : ∃ x : X.Pt, HasDim x (S.overhead O.level)
  proper : PQPProper t.proj
  etale : MiniEtale t.toRaw
  points : Nonempty (t.A (baseAlg R.k))
  through (x : t.A (baseAlg R.k)) : ∃ b : Badge S (baseAlg R.k), b.low O.level = t.raw.app x
  rooted {b : Badge S (baseAlg R.k)} {x} :
    b.low O.level = t.raw.app x → t.Rooted C r b

structure RecipeFacts (ν : D.Trace) : Prop where
  level : 0 < O.level
  sub {X Y : Space R.k} {H : GD X} {I : GD Y} {f : X ⟶ O.sp} {m n : ℤ}
    {j : Y ⟶ X} {F : I.Map H j} :
    Present m H f → ClosedImm j → Cup.Cart F → Charted Y → DimLE Y n →
    Present n I (j ≫ f)
  port {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} {n} :
    Present n H f → H.Tiled → ∀ x, x ∈ Cup.port H
  tiled {X Y : Space R.k} {H : GD X} {I : GD Y}
    {j : Y ⟶ X} {F : I.Map H j} :
    H.Tiled → ClosedImm j → Cup.Cart F → I.Tiled
  leaf {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} :
    Present (S.overhead O.level) H f → IrreducibleSpace X.Pt →
    Nonempty (Display f) ∧ ∀ t : Display f, t.Visible C r
  degree {X : Space R.k} {H : GD X} {f : X ⟶ O.sp} {n : ℤ}
    (z : ECy X n) (ls : List H.lineR) :
    Present n H f → n = S.overhead O.level + ls.length →
    (∀ x ∈ ls, x ∈ Cup.port H) →
    ∃! u, Computes C r ν H f z ls u

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Fid
