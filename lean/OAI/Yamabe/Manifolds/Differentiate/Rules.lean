module
public import OAI.Yamabe.Manifolds.FiniteProducts
public import OAI.Yamabe.Manifolds.DifferentiateNormedSpaces
public import OAI.Yamabe.Manifolds.Jet.Linear

namespace OAI

/-!
# Computing derivatives
-/

public section
namespace Yamabe.Manifolds

/-! ## Finite families -/

variable {ι : Type*} [Fintype ι] {Y F : ι → Type*} [∀ i, TopologicalSpace (Y i)]
  [∀ i, Space (Y i)] [∀ i, Model (Y i) (F i)]
  [∀ i, NormedAddCommGroup (F i)] [∀ i, NormedSpace ℝ (F i)]
  {X E : Type*} [TopologicalSpace X] [Space X] [Model X E]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [RegularModel X 1] [∀ i, RegularModel (Y i) 1]
  {f : ∀ i, X → Y i} {g : X → ∀ i, Y i} {x : X} {s : Set X}

@[dy]
lemma diffWithin_piMk_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hf : ∀ i, SmoothWithin 1 (f i) s x) (v : E) :
    diffWithin (fun x i => f i x) s x v = fun i => diffWithin (f i) s x v := by
  rw [diffWithin_pi hx hs hf]
  rfl

@[dy_eval g i]
lemma diffWithin_pi_apply_apply (hx : x ∈ s) (hs : UniqueDiffOnLeaves s)
    (hg : SmoothWithin 1 g s x) (i : ι) (v : E) :
    diffWithin (fun x => g x i) s x v = diffWithin g s x v i := by
  rw [diffWithin_pi_apply hx hs hg]
  rfl

end Yamabe.Manifolds
end

/-! ## Tactic with Jet -/

-- Public elaborator only, ordinary theorem terms output.
public meta section

namespace Yamabe.Manifolds.Differentiate
open Lean Meta Elab Tactic

/-- Close univ membership and thickness goals. -/
def closeUniv (gs : List MVarId) : MetaM (List MVarId) :=
  gs.filterM fun g => g.withContext do
    if ← g.isAssignedOrDelayedAssigned then return false
    let t ← instantiateMVars (← g.getType)
    let lemma? :=
      if t.isApp && t.isAppOf ``UniqueDiffOnLeaves && t.appArg!.isAppOf ``Set.univ then some ``uniqueDiffOnLeaves_univ
      else if t.isAppOfArity ``Membership.mem 5 && (t.getArg! 3).isAppOf ``Set.univ then
        some ``Set.mem_univ
      else none
    let some name := lemma? | return true
    withReducibleAndInstances do
      return (← observing? do
        let gs ← g.apply (← mkConstWithFreshMVarLevels name)
        unless gs.isEmpty do throwError "unexpected subgoals").isNone

def discharge : TacticM Unit := do
  let gs ← closeUniv (← getUnsolvedGoals)
  setGoals (← closeUniv (← Jet.solve gs))

/-- Rewrite derivatives using marked rules, leaving side goals. -/
syntax &"dy" dyArgs (" at " ident)? : tactic

elab_rules : tactic
  | `(tactic| dy $args:dyArgs $[at $h:ident]?) =>
    evalDy args h (discharge := discharge)

/-- Rewrite derivatives (conv). -/
elab &"dy" args:dyArgs : conv =>
  evalDy args (conv := true) (discharge := discharge)

end Yamabe.Manifolds.Differentiate

end

end OAI
