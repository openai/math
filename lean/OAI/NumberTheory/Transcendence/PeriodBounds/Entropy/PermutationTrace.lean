module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.SubfieldMatrices

/-!
# Permutation hatches

For a circuit consisting of `AdmissibleGate.perm` gates, composite action is also
a permutation hatch. We can reduce gate equality on such circuits to
elementwise agreement on labels (`hatch!`). For state equality,
`Circuit.Tactic` offers `state_circuit` turning into gate equality.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit

namespace AdmissibleGate.PermTrace

variable {ι : Type} {w : ValuedScale ι} {A B C D : Safe w}

lemma perm_idG :
    (idG : A ⇝ A) = perm (fun _ => Equiv.refl _) :=
  ext (funext (fun _ => Equiv.pmat_refl.symm))

lemma perm_seq (e : ∀ i, A i ≃ B i) (f : ∀ i, B i ≃ C i) :
    (perm e ⨟ (perm f : B ⇝ C) : A ⇝ C) =
      perm (fun i => (e i).trans (f i)) :=
  ext (funext fun i => (Equiv.pmat_trans (e i) (f i)).symm)

lemma perm_par (e : ∀ i, A i ≃ C i) (f : ∀ i, B i ≃ D i) :
    (perm e ⨷ perm f : A ◇ B ⇝ C ◇ D) =
      perm (fun i => (e i).prodCongr (f i)) :=
  ext (funext fun i => (Equiv.pmat_prodCongr (e i) (f i)).symm)

lemma perm_invG (e : ∀ i, A i ≃ B i) :
    (invG (perm e) : B ⇝ A) = perm (fun i => (e i).symm) := rfl

lemma perm_swapG :
    (swapG : A ◇ B ⇝ _) = perm (fun _ => Equiv.prodComm _ _) := rfl

lemma perm_assocG :
    (assocG : (A ◇ B) ◇ C ⇝ _) = perm (fun _ => Equiv.prodAssoc _ _ _) := rfl

lemma perm_leftG :
    (leftG : _ ⇝ A) = perm (fun _ => Equiv.punitProd _) := rfl

lemma perm_rightG :
    (rightG : _ ⇝ A) = perm (fun _ => Equiv.prodPUnit _) := rfl

lemma perm_ext {e f : ∀ i, A i ≃ B i} (h : ∀ i x, e i x = f i x) :
    (perm e : A ⇝ B) = perm f :=
  congrArg _ (funext fun i => Equiv.ext (h i))

-- checker lemmas
lemma leaf (A B : Safe w) (e : ∀ i, A i ≃ B i) : (perm e : A ⇝ B) = perm e := rfl

lemma stepSeq {g : A ⇝ B} {h : B ⇝ C} {e f} (p : g = perm e) (q : h = perm f) :
    g ⨟ h = perm (fun i => (e i).trans (f i)) := by rw [p, q, perm_seq]

lemma stepPar {g : A ⇝ B} {h : C ⇝ D} {e f} (p : g = perm e) (q : h = perm f) :
    g ⨷ h = perm (fun i => (e i).prodCongr (f i)) := by rw [p, q, perm_par]

lemma stepInv {g : A ⇝ B} {e} (p : g = perm e) :
    invG g = perm (fun i => (e i).symm) := by rw [p, perm_invG]

lemma finish {g h : A ⇝ B} {e f} (p : g = perm e) (q : h = perm f)
    (agree : ∀ i x, e i x = f i x) :
    g = h :=
  p.trans ((perm_ext agree).trans q.symm)

end AdmissibleGate.PermTrace

public meta section
open Lean Meta Elab Tactic

namespace AdmissibleGate.PermTrace

partial def cert (g : Expr) : MetaM Expr := do
  let g := g.headBeta.cleanupAnnotations
  let atom (name : Name) (r : Expr) (args : Array Expr) : MetaM Expr := do
    let r ← whnf r
    unless r.isAppOfArity ``Safe 2 do throwError "expected the Safe world"
    let #[ι, w] := r.getAppArgs
      | throwError "expected the Safe world"
    pure (mkAppN (mkConst name) (#[ι,w] ++ args))
  match g.getAppFn.constName?, g.getAppArgs with
  | some ``perm, #[i, w, a, b, e] =>
    pure (mkAppN (mkConst ``leaf) #[i,w,a,b,e])
  | some ``GateSystem.idG, #[r,_,a] => atom ``perm_idG r #[a]
  | some ``GateSystem.leftG, #[r,_,a] => atom ``perm_leftG r #[a]
  | some ``GateSystem.rightG, #[r,_,a] => atom ``perm_rightG r #[a]
  | some ``GateSystem.assocG, #[r,_,a,b,c] => atom ``perm_assocG r #[a,b,c]

  | some ``GateSystem.swapG, #[r,_,a,b] => atom ``perm_swapG r #[a,b]
  | some ``GateSystem.seq, #[_,_,_,_,_,f,h] =>
    mkAppM ``stepSeq #[← cert f, ← cert h]
  | some ``GateSystem.par, #[_,_,_,_,_,_,f,h] =>
    mkAppM ``stepPar #[← cert f, ← cert h]
  | some ``GateSystem.invG, #[_,_,_,_,f] =>
    mkAppM ``stepInv #[← cert f]
  | _, _ =>
    if let some h ← unfoldDefinition? g then
      withIncRecDepth <| cert h
    else throwError "not a permutation circuit: {g}"

def solve (goal : MVarId) : MetaM (List MVarId) := goal.withContext do
  let some (_, g, h) := (← instantiateMVars (← goal.getType)).eq?
    | throwError "expected a gate equality"
  let p ← mkAppM ``finish #[← cert g, ← cert h]
  check p
  let [m] ← goal.apply p
    | throwError "unexpected goals"
  return [m]

end AdmissibleGate.PermTrace

/-- Reduce an equality of gates in the canonical Safe world, built out of
permutation hatches and structural gates using `Circuit` syntax, to pointwise
equality of the composite permutations. Tries unfolding defined gates. -/
scoped elab &"hatch!" : tactic => liftMetaTactic AdmissibleGate.PermTrace.solve

end -- meta

end OAI.NumberTheory.Transcendence.PeriodBounds
