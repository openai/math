module
public import OAI.Tactic.SIMD.Basic
public meta import Lean.Elab.Deriving.Basic
public meta import Lean.Elab.Deriving.Util

/-! Derive a packed `Codec` for a record by transporting the (balanced) product codec. -/

namespace OAI.Tactic.SIMD

open Lean Elab Command

private meta partial def packTerm (fields : Array Name) (x : Ident) (start size : Nat) : CommandElabM Term :=
  if size = 0 then `(())
  else if size = 1 then `($x.$(mkIdent fields[start]!):ident)
  else do
    let l ← packTerm fields x start (size / 2)
    let r ← packTerm fields x (start + size / 2) (size - size / 2)
    `(($l, $r))

private meta partial def unpackTerm (y : Term) (size : Nat) : CommandElabM (Array Term) :=
  if size = 0 then pure #[]
  else if size = 1 then pure #[y]
  else do
    return (← unpackTerm (← `($y.1)) (size / 2)) ++
      (← unpackTerm (← `($y.2)) (size - size / 2))

private meta def handler (names : Array Name) : CommandElabM Bool := do
  for name in names do
    unless isStructure (← getEnv) name do return false
    let (.inductInfo indVal) ← getConstInfo name | return false
    let h ← liftTermElabM (Deriving.mkHeader ``Codec 0 indVal)
    let fields := getStructureFields (← getEnv) name
    let size := fields.size
    let x := mkIdent (if size == 0 then `_x else `x)
    let pack ← packTerm fields x 0 size
    let un ← unpackTerm x size
    elabCommand (← `(instance $(h.binders):bracketedBinder* : Codec $(h.targetType) :=
      Codec.via (fun $x:ident => $pack) (fun $x:ident => ⟨$un,*⟩)
        (fun _ => rfl) (fun _ => rfl)))
  return true

meta initialize registerDerivingHandler ``Codec handler

end OAI.Tactic.SIMD
