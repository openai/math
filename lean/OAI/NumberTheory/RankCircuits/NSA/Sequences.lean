/- Changed for OAI.NumberTheory.EllipticRank: bounded-history NSA model. -/
module
public import OAI.NumberTheory.RankCircuits.NSA.Internal

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w
open Filter ShelfModel

/-!
## Bridges to explicit representing sequences
-/

meta section
open Lean Meta Elab Tactic
open Transfer TransferMeta

/-- Prove a `Rep` or `Transfer.Tr` goal by the transfer compiler.
Requires all opaque data have corresponding `Rep` hypotheses,
and no proof captures. -/
scoped syntax (name := transferRepTac) &"transfer_rep" : tactic

def TransferMeta.proveRep (goal : Expr) : MetaM Expr := withNewMCtxDepth do
  let goal := goal.consumeMData
  let (mode,e) ←
    if goal.isAppOfArity ``Rep 5 then pure (Mode.data, goal.getArg! 3)
    else if goal.isAppOfArity ``Tr 3 then pure (Mode.prop, goal.getArg! 1)
    else throwError "expected Rep or Tr"
  let (s,st) ← parse mode e #[] {}
  let ctx ← getLCtx
  let mut xs := #[stageHole]
  let mut vs := #[goal.getArg! 0]
  for v in st.captures do
    if v.type.univ.isNone then throwError "proof capture"
    let mut pair := none
    for d in ctx do
      unless d.isImplementationDetail do
        let t := (← instantiateMVars d.type).consumeMData
        unless t.isAppOfArity ``Rep 5 do continue
        if (← isDefEq (t.getArg! 3) v.x) then
          pair := some (t.appArg!,d.toExpr)
          break
    let some (y,h) := pair | throwError "missing Rep for {v.x}"
    xs := (xs.push v.y).push v.h
    vs := (vs.push y).push h


  let pf := s.pf.replaceFVars xs vs
  validate pf
  unless ← isDefEq (← inferType pf) goal do
    throwError "representation mismatch"
  return pf

@[tactic transferRepTac] def evalTransferRep : Tactic := fun _ =>
  liftMetaTactic fun g => g.withContext do
    g.checkNotAssigned `transfer_rep
    g.assign (← proveRep (← instantiateMVars (← g.getType)))
    return []

end


open Transfer GermKit

theorem exists_rep_hy {α : Type u} (x : Hy α) :
    ∃ j, ∃ y : Sample → α, Rep j x y :=
  let ⟨_,_,h⟩ := g_surj _ (germEquiv _ x)
  ⟨_,_,rep_hy.mpr h.symm⟩

theorem pair_rep_hy {α : Type u} {β : Type v} (x : Hy α) (y : Hy β) :
    ∃ j, ∃ a : Sample → α, ∃ b : Sample → β, Rep j x a ∧ Rep j y b :=
  let ⟨_,_,_,h,g⟩ := pair_surj (germEquiv _ x) (germEquiv _ y)
  ⟨_,_,_,rep_hy.mpr h.symm,rep_hy.mpr g.symm⟩

theorem Rep.unique {j : Stage} {I : Obj.{u}} {x z : I} {α : Sample → Type u} {y : ∀ i, α i}
    (hx : Rep j x y) (hz : Rep j z y) :
    x = z :=
  payload_inj (hx.trans hz.symm)

/-- Distinguished infinite hypernatural. -/
def idx : ℕˢ := germ .first Sample.idx

@[internal] def atIndex (p : ℕ → Prop) (n : ℕˢ) := ★(p n)

theorem atIndex_idx (p : ℕ → Prop) :
    atIndex p idx ↔ ∀ᶠ i in full, p i.idx := by
  have h : Rep .first idx Sample.idx := rep_germ _ _
  change Tr .first _ (fun i => p i.idx)
  transfer_rep

end OAI.NumberTheory.RankCircuits.NSA
