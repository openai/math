module

public import OAI.NumberTheory.RankCircuits.XTrop.Grid
public import OAI.NumberTheory.RankCircuits.Cash.ParseLemmas
public meta import OAI.NumberTheory.RankCircuits.Trop.Builder

/-! Lifting comparisons along a Cash embedding. -/
namespace OAI.NumberTheory.RankCircuits.Tropic.X

@[expose] public section
namespace Map

universe u v

variable (k : Kit.{u}) (X : Type v) (e : Cash.Embedding X k.K)

abbrev le : X → X → Prop := letI := e.order; (· ≤ ·)
abbrev lt : X → X → Prop := letI := e.order; (· < ·)
abbrev ge : X → X → Prop := letI := e.order; (· ≥ ·)
abbrev gt : X → X → Prop := letI := e.order; (· > ·)

variable (x y : X)

theorem eq : (x = y) ↔ e.send x - e.send y = 0 :=
  letI := e.order
  (sub_eq_zero.trans e.mono.injective.eq_iff).symm

theorem weak : le k X e x y ↔ e.send x - e.send y ≤ 0 :=
  letI := e.order
  (sub_nonpos.trans e.mono.le_iff_le).symm

theorem strict : lt k X e y x ↔ ¬ e.send x - e.send y ≤ 0 :=
  letI := e.order
  not_le.symm.trans (not_congr (weak k X e x y))

theorem gap (hd : e.discrete = true) : Gap k (e.send x - e.send y) := by
  let := e.order
  constructor
  · intro h
    exact le_sub_iff_add_le'.mpr (e.gap hd y x (e.mono.lt_iff_lt.mp (sub_pos.mp h)))
  · intro h
    rw [le_neg,neg_sub]
    exact le_sub_iff_add_le'.mpr (e.gap hd x y (e.mono.lt_iff_lt.mp (sub_neg.mp h)))

end Map
end

public meta section
open Lean Meta

structure Adapter where
  u : Level
  src : Expr
  emb : Expr
  send : Expr
  discrete : Bool

def Adapter.ap (f : FieldCtx) (a : Adapter) (n : Name) : Expr :=
  mkApp3 (mkConst n [f.u,a.u]) f.kit a.src a.emb

-- As in Cash.Parse.adapter.
def adapter? (f : FieldCtx) (X : Expr) : MetaM (Option Adapter) := do
  let some u ← getDecLevel? X | return none
  let type := mkApp4 (mkConst ``Cash.Embedding [f.u,u]) X f.type
    (f.kit.getArg! 1) (f.kit.getArg! 2)
  let .some e ← trySynthInstance type | return none
  let term ← withTransparency .all <| whnf e
  unless term.isAppOfArity ``Cash.Embedding.mk 9 do return none
  let disc ← whnf (term.getArg! 7)
  return some ⟨u,X,e,term.getArg! 5,disc.isConstOf ``Bool.true⟩

end
end OAI.NumberTheory.RankCircuits.Tropic.X
