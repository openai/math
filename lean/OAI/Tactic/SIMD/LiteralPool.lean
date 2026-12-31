module
public meta import Lean.Expr
public meta import Lean.Data.PersistentHashMap

/-!
# Sharing big literals

Untrusted optimization for .olean file sizes. Try to reuse the *same*
literal whenever embedding a large nat more than once. Works within a
module; to use across modules, store the value in a constant.
-/

public meta section
namespace OAI.Tactic.SIMD

open Lean

structure LiteralPool where
  map : PersistentHashMap Nat Expr := {}
deriving Inhabited

/-- Intern large nat literals in an **application tree**. Other nodes
(e.g. constants) are left untouched. For generated literal encodings,
not for general terms: no accounting for DAG sharing inside `e`. Also,
prefer good distribution of low bits of large numbers (for hashing); see
`mkBigNat`.
-/
def LiteralPool.shareApps (p : LiteralPool) (e : Expr) : Expr × LiteralPool :=
  match e with
  | .lit (.natVal n) =>
    if n ≤ 0xffff_ffff_ffff_ffff then (e,p)
    else
      match p.map.find? n with
      | some x => (x,p)
      | none => (e, ⟨p.map.insert n e⟩)
  | .app f a =>
    let (f',p) := p.shareApps f
    let (a',p) := p.shareApps a
    (e.updateApp! f' a', p)
  | _ => (e,p)

end OAI.Tactic.SIMD
