module

public import Mathlib.CategoryTheory.Category.Basic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Place

/-!
# Records

Pure row and chart data of P2 §§stack:chart, topos:records, standard:stage.
A chart with rows gives a prestack presentation by making row reindexings
invertible comparisons between points of the chart. When comparing charts
we need a choice of placement of rows of the target in those of the source.
Rather than choose coherently, we specify maps for *every* such choice
("record"). This file contains the input data, not the prestack construction.
-/

@[expose] public section

open Cardinal CategoryTheory

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Record

/-- Palette with rows. Think: `label` reports the token (usually a color)
carried by a row. Empty palette allowed. -/
structure Rows (κ : Cardinal.{0}) where
  Row : Type
  Token : Type
  label : Row → Token
  aleph0_le : ℵ₀ ≤ κ
  row_le : #Row ≤ κ
  fiber_eq : ∀ t : Token, #{r // label r = t} = κ

variable {κ : Cardinal.{0}} {R S T : Rows κ}

/-- Placement/record for a specified pullback on tokens. -/
abbrev Placement (R S : Rows κ) (f : S.Token → R.Token) :=
  Shadow.Place (fun r => f (S.label r)) R.label

namespace Placement

variable {f : S.Token → R.Token} {g : T.Token → S.Token}

/-- Identity placement. -/
def refl (R : Rows κ) : Placement R R (fun x => x) :=
  ⟨Function.Embedding.refl _, fun _ => rfl⟩
/-- Composing two placements. -/
def thenPlace (p : Placement R S f) (q : Placement S T g) :
    Placement R T (fun x => f (g x)) :=
  p.comp (q.relabel f)

/-- Change only the token map, up to equality. -/
def adjust {f' : S.Token → R.Token} (p : Placement R S f) (e : f = f') : Placement R S f' :=
  ⟨p.emb, e ▸ p.keeps⟩

end Placement

/-- Row injections. -/
abbrev Rows.Move (R : Rows κ) := Placement R R (fun x => x)

universe v u

/-- A palette and a chart with row action. The category `A` will be affines. -/
structure Chart (κ : Cardinal.{0}) (A : Type u) [Category.{v} A] extends Rows κ where
  obj : A
  act : toRows.Move → (obj ⟶ obj)
  act_refl : act (Placement.refl _) = 𝟙 obj
  act_thenPlace (p q : toRows.Move) : act (p.thenPlace q) = act p ≫ act q

variable {A : Type u} [Category.{v} A] {X Y Z : Chart κ A}

namespace Chart

/-- Comparison of two charts. We pull back tokens, then get a map for each
choice of record. -/
structure Map (X Y : Chart κ A) where
  token : Y.Token → X.Token
  run : Placement X.toRows Y.toRows token → (X.obj ⟶ Y.obj)
  run_pre (m : X.Move) (p) : run (m.thenPlace p) = X.act m ≫ run p
  run_post (p) (m : Y.Move) : run (p.thenPlace m) = run p ≫ Y.act m

/-- Identity chart comparison. -/
def refl (X : Chart κ A) : Map X X :=
  ⟨(fun x => x), X.act, X.act_thenPlace, X.act_thenPlace⟩
/-- Type of records over a given comparison. -/
abbrev Map.Plan (s : Map X Y) := Placement X.toRows Y.toRows s.token

/-- Composition relation on chart comparisons (a compatible triangle).
We do not expect arbitrary chart comparisons to compose: placements for
the composite need not be composites of placements. -/
structure Comp (s : Map X Y) (t : Map Y Z) (u : Map X Z) : Prop where
  token : (fun x => s.token (t.token x)) = u.token
  run (p : s.Plan) (q : t.Plan) :
    u.run ((p.thenPlace q).adjust token) = s.run p ≫ t.run q

end Chart

/-- Diagram of record data, usually indexed by contexts of legs. -/
structure System (κ : Cardinal.{0}) (A : Type u) [Category.{v} A] (C : Type*) [Category.{_} C] where
  chart : C → Chart κ A
  map {c d : C} : (c ⟶ d) → Chart.Map (chart c) (chart d)
  map_id c : map (𝟙 c) = (chart c).refl
  comp {c d e} (s : c ⟶ d) (t : d ⟶ e) : Chart.Comp (map s) (map t) (map (s ≫ t))

end OAI.NumberTheory.Langlands.FundamentalCurve.Record
