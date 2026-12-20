module
public meta import Lean.Meta.AppBuilder
public meta import Lean.Meta.LitValues

public meta section
namespace OAI.NumberTheory.RankCircuits.Tropic.NatChain
open Lean Meta

/-- End-of-parse `trop` trigger along a unary scale family `f : Nat → K`.
Attribute on a lemma of the form `∀ (i j : Nat), i < j → ...`. Given
parsed field terms `f i` for closed natural indices, applies the lemma on
adjacent pairs in sorted order. One lemma per family; no further triggers
on these lemma instances. Thus e.g. to compare a later index with an earlier
one, `...` should express a relation composable by `trop`.

Both f and the lemma must be universe-monomorphic. Use only on families
where closed indices reduce safely with ordinary whnf (and kernel conversion).
-/
syntax (name := _root_.trop_nat_chain) "trop_nat_chain " ident : attr

initialize attrs : SimpleScopedEnvExtension (Name × Name) (NameMap Name) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun s (f, rule) => s.insert f rule }

initialize registerBuiltinAttribute {
  name := `trop_nat_chain
  descr := "trop comparisons along a numeric sequence"
  add := fun n stx k => do
    let f ← resolveGlobalConstNoOverload stx[1]
    MetaM.run' do
      let rule ← getConstInfo n
      forallTelescope rule.type fun xs _ => do
        if xs.size < 3 then throwError "expected ∀ (i j : Nat), i < j → ..."
        let nat := mkConst ``Nat
        unless (← isDefEq (← inferType xs[0]!) nat) && (← isDefEq (← inferType xs[1]!) nat) do
          throwError "expected ∀ (i j : Nat), i < j → ..."
        unless ← isDefEq (← inferType xs[2]!) (mkApp2 (mkConst ``Nat.lt) xs[0]! xs[1]!) do
          throwError "expected ∀ (i j : Nat), i < j → ..."
      unless rule.levelParams.isEmpty && (← isProp rule.type) do
        throwError "expected a universe-monomorphic lemma"
    attrs.add (f, n) k }

abbrev Calls := NameMap (Array Expr)

def record (calls : Calls) (e : Expr) : MetaM Calls := do
  let .app (.const f []) i := e | return calls
  unless (attrs.getState (← getEnv)).contains f do return calls
  return calls.insert f (((calls.find? f).getD #[]).push i)

def facts (calls : Calls) : MetaM (Array (Expr × Expr)) := withDefault do
  let mut out := #[]
  let env ← getEnv
  for (f, is) in calls do
    let some rule := (attrs.getState env).find? f | continue
    if !env.contains rule || is.size ≤ 1 then continue
    let vals ← is.filterMapM fun i => do
      if i.hasFVar || i.hasMVar then return none
      unless ← isDefEq (← inferType i) (mkConst ``Nat) do
        throwError "trop_nat_chain: expected natural index for {f}"
      let some v ← getNatValue? (← whnf i) | return none
      unless ← isDefEq i (mkRawNatLit v) do return none
      return some (i,v)
    let vals := vals.mergeSort fun x y => x.2 ≤ y.2
    for (i,x) in vals, (j,y) in vals[1:] do
      if x == y then
        if i != j then
          let a := mkApp (mkConst f) i
          let b := mkApp (mkConst f) j
          out := out.push (← mkEq a b, ← mkEqRefl a)
      else
        let lt := mkApp3 (mkConst ``Nat.le_of_ble_eq_true) (mkApp (mkConst ``Nat.succ) i) j
          (← mkEqRefl (mkConst ``Bool.true))
        let h := mkApp3 (mkConst rule) i j lt
        out := out.push (← inferType h, h)
  return out

end OAI.NumberTheory.RankCircuits.Tropic.NatChain
