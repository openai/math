module
public import OAI.NumberTheory.RankCircuits.Rich.Tactic

public section

set_option backward.isDefEq.respectTransparency false
set_option backward.inferInstanceAs.wrap.reuseSubInstances false

namespace OAI.NumberTheory.RankCircuits.NSA

universe u

theorem hoistAux {I : Obj} {α β : I → Sort u} {x : ∀ i, α i} {y : ∀ i, β i}
    (h : ∀ i, x i ≍ y i) : x ≍ y :=
  Function.hfunext rfl (by rintro i _ e; obtain rfl := eq_of_heq e; exact h i)

public meta section

open Lean Meta Elab Tactic

/-- Given terms proving `vᵢ ≍ xᵢ` with RHS free variables in dependency
order, replace those variables by `vᵢ` in target. For abstractible goals
(target is well-typed as a function of the variables). -/
elab "replace_using " ts:term,+ : tactic => withMainContext do
  let mut xs := #[]
  let mut vs := #[]
  let mut hs := #[]
  for t in ts.getElems do
    let h ← instantiateMVars (← elabTerm t none)
    let e ← inferType h
    unless e.isAppOfArity ``HEq 4 do throwError "expected HEq"
    let x := e.appArg!
    unless x.isFVar do throwError "expected variable, got {x}"
    xs := xs.push x
    vs := vs.push (e.getArg! 1)
    hs := hs.push h
  let g ← getMainGoal
  let m ← mkLambdaFVars xs (← instantiateMVars (← g.getType))
  check m
  let th ← mkHCongrWithArity m xs.size
  let mut p := th.proof
  for x in xs, v in vs, h in hs, k in th.argKinds do
    let h ← match k with
      | .eq => mkEqOfHEq h
      | .heq => pure h
      | _ => throwError "unsupported"
    p := mkApp3 p v x h
  p ← mkEqOfHEq p
  let new ← Core.betaReduce (mkAppN m vs)
  check p
  let q ← mkFreshExprSyntheticOpaqueMVar new (← g.getTag)
  g.assign (← mkEqMP p q)
  replaceMainGoal [q.mvarId!]

/-- Hoist petit families: `small_hoist x y with P r f` replaces
(free variables) x,y in target by `fun i => x (r (f i))` etc. Here
r:P→I and f:I→P internal, P a probe. May be dependent (y family
depending on x) so long as target is well-typed as a function of the
variables (in order). Uses `rich` to prove `Knotted x` etc. -/
macro "small_hoist " xs:ident+ " with " P:ident r:ident f:ident : tactic => do
  let joint ← xs.foldrM (fun x j =>
    `(OnKernel.and (by exact (by rich : Knotted @$x)) $j))
    (← `(OnKernel.all (R := fun _ _ => True) (fun _ _ => trivial)))
  let mut h ← `(k i)
  let mut eqs := #[]
  for x in xs do
    eqs := eqs.push (← `(show (@fun i => @$x ($r ($f i))) ≍ @$x from
      hoistAux (fun i => ($h).1)))
    h ← `(($h).2)
  `(tactic|
    (obtain ⟨$P:ident,$r:ident,$f:ident,k⟩ := OnKernel.factor $joint
     replace_using $eqs,*
     clear k))

end

example {I : Obj} (D : I → Obj) (x : ∀ i, D i) (h : Petit D) (hx : Petit x) :
    Nonempty (∀ i, Subtype (· = x i)) := by
  small_hoist D x with P r f
  exact ⟨fun _ => ⟨_,rfl⟩⟩

@[rich high] theorem Knotted.proofs {I : Obj} {p : I → Prop} (x : ∀ i, p i) :
    Knotted x := OnKernel.all fun _ _ => proof_irrel_heq ..

end OAI.NumberTheory.RankCircuits.NSA
