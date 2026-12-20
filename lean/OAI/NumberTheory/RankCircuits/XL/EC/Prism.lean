module

public import Mathlib.FieldTheory.AlgebraicClosure
public import Mathlib.Algebra.Algebra.Rat

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.EC

namespace Prism

open Polynomial
variable {F : Type*} [Field F] [CharZero F]
variable {x a b : F} {f g : F → F}

lemma algDiv (h : IsAlgebraic ℚ a) (k : IsAlgebraic ℚ b) : IsAlgebraic ℚ (a/b) := by
  rw [div_eq_mul_inv]; exact h.mul k.inv

lemma algRat (F : Type*) [Field F] [CharZero F] (q : ℚ) : IsAlgebraic ℚ (q : F) := by
  simpa using (isAlgebraic_algebraMap (A := F) q)

lemma algZero (F : Type*) [Field F] [CharZero F] (_ : Unit) : IsAlgebraic ℚ (0 : F) :=
  isAlgebraic_zero
lemma algOne (F : Type*) [Field F] [CharZero F] (_ : Unit) : IsAlgebraic ℚ (1 : F) :=
  isAlgebraic_one

lemma algNum (F : Type*) [Field F] [CharZero F] (n : ℕ) [n.AtLeastTwo] (_ : Unit) :
    IsAlgebraic ℚ (ofNat(n) : F) := by
  simpa using (algRat (F := F) ofNat(n))

def Path (x a : F) (f : F → F) : Prop :=
  ∃ p : Polynomial (algebraicClosure ℚ F), aeval x p = a ∧ ∀ t, aeval t p = f t

theorem transfer (hx : Transcendental ℚ x) (e : a = b)
    (h : Path x a f) (k : Path x b g) : ∀ t, f t = g t := by
  obtain ⟨p,rfl,f⟩ := h
  obtain ⟨q,rfl,g⟩ := k
  obtain rfl := (transcendental_iff_injective.mp hx.algebraicClosure) e
  exact fun t => (f t).symm.trans (g t)

lemma Path.arg (x : F) : Path x x (fun t => t) := ⟨X,aeval_X _,fun _ => aeval_X _⟩
lemma Path.const (x : F) (h : IsAlgebraic ℚ a) : Path x a (fun _ => a) :=
  ⟨C ⟨a,mem_algebraicClosure_iff.mpr h⟩,aeval_C _ _,fun _ => aeval_C _ _⟩

lemma Path.add (h : Path x a f) (k : Path x b g) :
    Path x (a+b) (fun t => f t + g t) := by
  obtain ⟨p,rfl,m⟩ := h
  obtain ⟨q,rfl,n⟩ := k
  exact ⟨p+q,map_add ..,fun t => by rw [map_add,m,n]⟩

lemma Path.sub (h : Path x a f) (k : Path x b g) :
    Path x (a-b) (fun t => f t - g t) := by
  obtain ⟨p,rfl,m⟩ := h
  obtain ⟨q,rfl,n⟩ := k
  exact ⟨p-q,map_sub ..,fun t => by rw [map_sub,m,n]⟩

lemma Path.mul (h : Path x a f) (k : Path x b g) :
    Path x (a*b) (fun t => f t * g t) := by
  obtain ⟨p,rfl,m⟩ := h
  obtain ⟨q,rfl,n⟩ := k
  exact ⟨p*q,map_mul ..,fun t => by rw [map_mul,m,n]⟩

lemma Path.neg (h : Path x a f) : Path x (-a) (fun t => -f t) := by
  obtain ⟨p,rfl,m⟩ := h
  exact ⟨-p,map_neg ..,fun t => by rw [map_neg,m]⟩

lemma Path.pow (n : ℕ) (h : Path x a f) : Path x (a^n) (fun t => f t ^ n) := by
  obtain ⟨p,rfl,m⟩ := h
  exact ⟨p^n,map_pow ..,fun t => by rw [map_pow,m]⟩

lemma Path.div (h : Path x a f) (k : IsAlgebraic ℚ b) :
    Path x (a/b) (fun t => f t / b) := by
  simp only [div_eq_mul_inv]
  exact h.mul (.const x k.inv)

end Prism
end OAI.NumberTheory.RankCircuits.XL.EC
end
end

public meta section
namespace OAI.NumberTheory.RankCircuits.XL.EC.Prism

open Lean Meta Elab

private def bases : MetaM (Array (Expr × Expr)) := do
  let mut bs := #[]
  for d in ← getLCtx do
    unless d.isImplementationDetail do
      let t := (← instantiateMVars d.type).headBeta.consumeMData
      match_expr t with
      | IsAlgebraic r _ _ _ _ b =>
        if r.isConstOf ``Rat then bs := bs.push (b,d.toExpr)
      | _ => pure ()
  return bs

private partial def prove (bs : Array (Expr × Expr)) (x : Option Expr) (e : Expr) :
    MetaM Expr := withIncRecDepth do
  let e := e.headBeta.consumeMData
  let same (a) := withReducibleAndInstances <| withNewMCtxDepth <| isDefEq e a
  let fixed (p) : MetaM Expr := match x with
    | some t => mkAppM ``Path.const #[t,p]
    | none => pure p
  let choose (alg path : Name) := if x.isSome then path else alg
  if let some t := x then
    if ← same t then return ← mkAppM ``Path.arg #[t]
  for (b,p) in bs do
    if ← same b then return ← fixed p
  match_expr e with
  | OfNat.ofNat ty n _ =>
    let u := mkConst ``Unit.unit
    let p ← match n.rawNatLit? with
      | some 0 => mkAppM ``algZero #[ty,u]
      | some 1 => mkAppM ``algOne #[ty,u]
      | _ => mkAppM ``algNum #[ty,n,u]
    fixed p
  | Rat.cast ty _ a => fixed (← mkAppM ``algRat #[ty,a])
  | HAdd.hAdd _ _ _ _ a b =>
    mkAppM (choose ``IsAlgebraic.add ``Path.add) #[← prove bs x a, ← prove bs x b]
  | HSub.hSub _ _ _ _ a b =>
    mkAppM (choose ``IsAlgebraic.sub ``Path.sub) #[← prove bs x a, ← prove bs x b]
  | HMul.hMul _ _ _ _ a b =>
    mkAppM (choose ``IsAlgebraic.mul ``Path.mul) #[← prove bs x a, ← prove bs x b]
  | Neg.neg _ _ a =>
    mkAppM (choose ``IsAlgebraic.neg ``Path.neg) #[← prove bs x a]
  | HDiv.hDiv _ _ _ _ a b =>
    mkAppM (choose ``algDiv ``Path.div) #[← prove bs x a, ← prove bs none b]
  | Inv.inv _ _ a =>
    fixed (← mkAppM ``IsAlgebraic.inv #[← prove bs none a])
  | HPow.hPow _ _ _ _ a n =>
    let p ← prove bs x a
    if x.isSome then mkAppM ``Path.pow #[n,p] else mkAppM ``IsAlgebraic.pow #[p,n]
  | _ =>
    if let .fvar id := e then
      if let some a := (← id.getDecl).value? then
        return ← prove bs x a
    throwError "not an expression Prism can evaluate: {e}"

end OAI.NumberTheory.RankCircuits.XL.EC.Prism
namespace OAI.NumberTheory.RankCircuits.XL.EC

open Lean Meta Elab Prism

/-- Given `hx : Transcendental ℚ x` and a polynomial equality `e` in `x`,
`refract% hx e` specializes `x` to an arbitrary value. Atomic pieces
besides `x`: OfNat numerals, rational casts, or `a` with a local
`IsAlgebraic ℚ a` assumption (defeq at instances). Division/inverse
allowed if denominator is an algebraic expression.
-/
scoped elab:max "refract% " hx:term:max ppSpace e:term:max : term => do
  let h ← Term.elabTermAndSynthesize hx none
  let e ← Term.elabTermAndSynthesize e none
  let some (_,a,b) := (← instantiateMVars (← inferType e)).headBeta.eq? |
    throwError "expected equality"
  match_expr (← instantiateMVars (← inferType h)).headBeta.consumeMData with
  | Transcendental _ _ _ _ _ x =>
    let bs ← bases
    mkAppM ``transfer #[h,e, ← prove bs (some x) a, ← prove bs (some x) b]
  | _ => throwError "expected transcendence"

/-- Solve algebraicity by closure properties (`refract%`'s conventions). -/
scoped elab "prism_alg" : tactic => Tactic.withMainContext do
  let g ← Tactic.getMainGoal
  match_expr (← Tactic.getMainTarget).headBeta.consumeMData with
  | IsAlgebraic _ _ _ _ _ x =>
    g.assignIfDefEq (← prove (← bases) none x)
    Tactic.replaceMainGoal []
  | _ => throwError "expected algebraicity"

end OAI.NumberTheory.RankCircuits.XL.EC
