module

public import OAI.NumberTheory.RankCircuits.NSA.Algebra

@[expose] public section
noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u v w

@[internal] def FintObj (I : Obj) : Obj := ★(Fintype I)
@[internal] def DecEqObj (I : Obj) : Obj := ★(DecidableEq I)

class HIdx (I : Obj) where
  idxFin : FintObj I
  idxDec : DecEqObj I

export HIdx (idxFin idxDec)

instance (d : ℕˢ) : HIdx (HFin d) := ⟨★(inferInstance), ★(inferInstance)⟩

/-- Variant of ★ including the chosen index data for each specified internal index
(use an expression returning the Obj). Also accepts ordinary slots in extra brackets. -/
scoped syntax:max "★ᵢ[" term,* "]" ("[" starSlot,* "]")? "(" term ")" : term

open Lean in
macro_rules
  | `(★ᵢ[$xs,*] $[[$ys,*]]? ($b)) => do
    let mut slots := #[]
    for x in xs.getElems do
      slots := slots.push (← `(starSlot| fin := idxFin (I := $x)))
      slots := slots.push (← `(starSlot| dec := idxDec (I := $x)))
    if let some ys := ys then
      slots := slots ++ ys.getElems
    `(★[$slots,*]($b))

instance (priority := 50) (I : Obj) [HIdx I] : HFinite I := by
  have h : IsHFinite I := ★ᵢ[I](inferInstance)
  exact ⟨h⟩

instance (α : Type*) [Fintype α] [DecidableEq α] : HIdx (fixed α) :=
  ⟨★(inferInstance), ★(inferInstance)⟩

instance {I : Obj.{u}} {J : Obj.{v}} [HIdx I] [HIdx J] : HIdx (I ×ᵢ J) :=
  ⟨★ᵢ[I,J](inferInstance), ★ᵢ[I,J](inferInstance)⟩

/-- Endow an arbitrary hyperfinite I with HIdx. Use `letI := HIdx.classical I`
and note the usual caution about composing data instances (non-defeq diamonds). -/
@[implicit_reducible] def HIdx.classical (I : Obj) [i : HFinite I] : HIdx I :=
  ⟨★(letI := i; Fintype.ofFinite I), ★(Classical.typeDecidableEq I)⟩

instance (I : Obj) : Subsingleton (HIdx I) := by
  constructor
  rintro ⟨f,d⟩ ⟨f',d'⟩
  congr 1 <;> standardize <;> exact Subsingleton.elim ..

instance (I : Obj.{u}) :
    Law (HIdx I) ((internalSpace Dyn.{u}).prod (internalSpace Dyn.{u})) :=
  Law.pull fun i => (@idxFin I i, @idxDec I i)

instance (I : Obj) : AllLegal (HIdx I) :=
  ⟨fun i => legal_all (@idxFin I i, @idxDec I i)⟩

@[legal]
theorem legal_idxFin : Legal (@idxFin) := by
  legal_intro P I hI i h
  exact h.1

@[legal]
theorem legal_idxDec : Legal (@idxDec) := by
  legal_intro P I hI i h
  exact h.2

@[legal]
theorem legal_idxMk : Legal (@HIdx.mk) := by
  legal_intro P I hI f hf d hd
  exact ⟨hf,hd⟩

example : Legal (fun n => idxFin (I := HFin n)) := by legal

end OAI.NumberTheory.RankCircuits.NSA
