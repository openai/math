module
public import OAI.NumberTheory.RankCircuits.NSA.StdPart
public meta import Lean

public section
namespace OAI.NumberTheory.RankCircuits.NSA

namespace ShadowPart

open EmbedStd (up)

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [EmbedStd K]
variable {x y : K} {a b : ℝ}

/-- Relation using an exact representative. -/
@[expose] def Sharp (x : K) (a : ℝ) : Prop := x = up a

namespace Sharp

lemma weaken (h : Sharp x a) : HasSt x a := by
  rw [h]
  exact HasSt.of_up a

lemma std_atom (a : ℝ) : Sharp (std a) a := rfl
lemma residue_atom (g : Scale) (a : ℝ) : Sharp (g.ofReal a) a := rfl

variable (K) in
lemma atom (a : ℝ) : Sharp (up a : K) a := rfl

-- True parameter to enable instance inference through the last explicit argument
variable (K) in
lemma zero (_ : True) : Sharp (0 : K) (0) := by
  rw [Sharp, EmbedStd.zero]
variable (K) in
lemma one (_ : True) : Sharp (1 : K) (1) := by
  rw [Sharp, EmbedStd.one]
variable (K) in
lemma ofNat (n : ℕ) [n.AtLeastTwo] (_ : True) : Sharp (ofNat(n) : K) (ofNat(n)) := by
  rw [Sharp, EmbedStd.ofNat]
variable (K) in
lemma natCast (n : ℕ) : Sharp (↑n : K) (↑n) := by
  rw [Sharp, EmbedStd.natCast]
variable (K) in
lemma intCast (n : ℤ) : Sharp (↑n : K) (↑n) := by
  rw [Sharp, EmbedStd.intCast]
variable (K) in
lemma ratCast (n : ℚ) : Sharp (↑n : K) (↑n) := by
  rw [Sharp, EmbedStd.ratCast]
lemma neg (h : Sharp x a) : Sharp (-x) (-a) := by
  rw [Sharp, EmbedStd.neg, h]
lemma inv (h : Sharp x a) : Sharp (x⁻¹) (a⁻¹) := by
  rw [Sharp, EmbedStd.inv, h]
lemma abs (h : Sharp x a) : Sharp (|x|) (|a|) := by
  rw [Sharp, EmbedStd.abs, h]
lemma add (h : Sharp x a) (k : Sharp y b) : Sharp (x+y) (a+b) := by
  rw [Sharp, EmbedStd.add, h, k]
lemma mul (h : Sharp x a) (k : Sharp y b) : Sharp (x*y) (a*b) := by
  rw [Sharp, EmbedStd.mul, h, k]
lemma sub (h : Sharp x a) (k : Sharp y b) : Sharp (x-y) (a-b) := by
  rw [Sharp, EmbedStd.sub, h, k]
lemma div (h : Sharp x a) (k : Sharp y b) : Sharp (x/y) (a/b) := by
  rw [Sharp, EmbedStd.div, h, k]
lemma pow (h : Sharp x a) (n : ℕ) : Sharp (x^n) (a^n) := by
  rw [Sharp, EmbedStd.pow, h]
lemma min (h : Sharp x a) (k : Sharp y b) : Sharp (min x y) (min a b) := by
  rw [Sharp, EmbedStd.min, h, k]
lemma max (h : Sharp x a) (k : Sharp y b) : Sharp (max x y) (max a b) := by
  rw [Sharp, EmbedStd.max, h, k]

lemma eq (h : Sharp x a) (k : Sharp y b) : a = b ↔ x = y := by rw [h,k,EmbedStd.eq]
lemma le (h : Sharp x a) (k : Sharp y b) : a ≤ b ↔ x ≤ y := by rw [h,k,EmbedStd.le]
lemma lt (h : Sharp x a) (k : Sharp y b) : a < b ↔ x < y := by rw [h,k,EmbedStd.lt]

end Sharp


lemma div (h : HasSt x a) (k : Sharp y b) : HasSt (x/y) (a/b) := by
  simp_rw [div_eq_mul_inv]
  exact h.mul k.inv.weaken

lemma imp {p p' q q' : Prop} (h : p ↔ p') (k : q ↔ q') : (p → q) ↔ (p' → q') :=
  imp_congr h k

end ShadowPart

meta section

open Lean Meta Elab Tactic

namespace ShadowPart


private structure Rep where
  sharp : Bool
  pf : Expr

private def weak (p : Rep) : MetaM Expr := do
  if !p.sharp then return p.pf
  mkAppM ``Sharp.weaken #[p.pf]

private def binary (exactName weakName : Name) (f g : Rep) : MetaM Rep := do
  if f.sharp && g.sharp then
    return ⟨true, ← mkAppM exactName #[f.pf, g.pf]⟩
  return ⟨false, ← mkAppM weakName #[← weak f, ← weak g]⟩

private structure Ctx where
  K : Expr
  atom : Expr → MetaM Expr
  hints : Array (Expr × Expr)

private def isReal (t : Expr) : Bool := t.consumeMData.isConstOf ``Real
private def head (e : Expr) : Expr := e.consumeMData.headBeta.consumeMData

private structure Cache where
  reps : Std.HashMap Expr Rep := {}
  props : Std.HashMap Expr Expr := {}

private abbrev M := StateRefT Cache MetaM

private def scalarStep (c : Ctx) (parse : Expr → M Rep) (e : Expr) : M Rep := do
  for (a,h) in c.hints do
    if ← withReducibleAndInstances (isDefEq a e) then
      return ⟨false,h⟩
  let atom : M Rep := return ⟨true, ← c.atom e⟩
  let lit (n : Name) (args : Array Expr := #[]) : M Rep :=
    return ⟨true, ← mkAppM n (#[c.K] ++ args)⟩
  let bin (a b : Expr) (n m : Name) : M Rep := do
    return ← binary n m (← parse a) (← parse b)

  let un (a : Expr) (n m : Name) (args : Array Expr := #[]) : M Rep := do
    let f ← parse a
    return ⟨f.sharp, ← mkAppM (if f.sharp then n else m) (#[f.pf] ++ args)⟩
  match_expr e with
  | OfNat.ofNat _ i _ =>
    match (head i).rawNatLit? with
    | some 0 => lit ``Sharp.zero #[mkConst ``True.intro]
    | some 1 => lit ``Sharp.one #[mkConst ``True.intro]
    | some _ => lit ``Sharp.ofNat #[i,mkConst ``True.intro]
    | none => atom
  | Nat.cast _ _ n => lit ``Sharp.natCast #[n]
  | Int.cast _ _ n => lit ``Sharp.intCast #[n]
  | Rat.cast _ _ n => lit ``Sharp.ratCast #[n]
  | HAdd.hAdd i j _ _ a b =>
    if isReal i && isReal j then bin a b ``Sharp.add ``HasSt.add else atom
  | HSub.hSub i j _ _ a b =>
    if isReal i && isReal j then bin a b ``Sharp.sub ``HasSt.sub else atom
  | HMul.hMul i j _ _ a b =>
    if isReal i && isReal j then bin a b ``Sharp.mul ``HasSt.mul else atom
  | Min.min _ _ a b => bin a b ``Sharp.min ``HasSt.min
  | Max.max _ _ a b => bin a b ``Sharp.max ``HasSt.max
  | Neg.neg _ _ a => un a ``Sharp.neg ``HasSt.neg
  | abs _ _ _ a => un a ``Sharp.abs ``HasSt.abs
  | HPow.hPow i j _ _ a b =>
    if isReal i && j.consumeMData.isConstOf ``Nat then
      un a ``Sharp.pow ``HasSt.pow #[b]
    else atom
  | HDiv.hDiv i j _ _ a b =>
    unless isReal i && isReal j do return ← atom
    let f ← parse a
    let g ← parse b
    unless g.sharp do throwError "exact representative needed for divisor"
    return ⟨f.sharp, ← mkAppM (if f.sharp then ``Sharp.div else ``div) #[f.pf, g.pf]⟩
  | Inv.inv _ _ a =>
    let f ← parse a
    unless f.sharp do throwError "exact representative needed for inverse"
    return ⟨true, ← mkAppM ``Sharp.inv #[f.pf]⟩
  | _ => atom

private partial def scalar (c : Ctx) (e : Expr) : M Rep := do
  let e := head e
  if let some s := (← get).reps[e]? then return s
  Core.checkSystem "shadow_part"
  let r ← withIncRecDepth (scalarStep c (scalar c) e)
  modify fun s => {s with reps := s.reps.insert e r}
  return r

private def propStep (c : Ctx) (parse : Expr → M Expr) (e : Expr) : M Expr := do
  let refl : M Expr := return mkApp (mkConst ``Iff.rfl) e
  let cmp (t a b : Expr) (n m : Name) : M Expr := do
    if !isReal t then return ← refl
    return (← binary n m (← scalar c a) (← scalar c b)).pf
  if let .forallE _ d b _ := e then
    if !b.hasLooseBVars && (← isProp d) then
      return ← mkAppM ``imp #[← parse d, ← parse b]
    return ← refl
  match_expr e with
  | And p q => return ← mkAppM ``and_congr #[← parse p, ← parse q]
  | Or p q => return ← mkAppM ``or_congr #[← parse p, ← parse q]
  | Iff p q => return ← mkAppM ``iff_congr #[← parse p, ← parse q]
  | Not p => return ← mkAppM ``not_congr #[← parse p]
  | Eq t a b => cmp t a b ``Sharp.eq ``HasSt.eq
  | Ne t a b =>
    if !isReal t then return ← refl
    return ← mkAppM ``not_congr #[← cmp t a b ``Sharp.eq ``HasSt.eq]
  | LE.le t _ a b => cmp t a b ``Sharp.le ``HasSt.le
  | LT.lt t _ a b => cmp t a b ``Sharp.lt ``HasSt.lt
  | GE.ge t _ a b => cmp t b a ``Sharp.le ``HasSt.le
  | GT.gt t _ a b => cmp t b a ``Sharp.lt ``HasSt.lt
  | _ => refl

private partial def prop (c : Ctx) (e : Expr) : M Expr := do
  let e := head e
  if let some s := (← get).props[e]? then return s
  Core.checkSystem "shadow_part"
  let r ← withIncRecDepth (propStep c (prop c) e)
  modify fun s => {s with props := s.props.insert e r}
  return r

private def closed (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then throwError "unexpected metavariable"
  return e

private def mkHint (K h : Expr) : MetaM (Expr × Expr) := do
  let t := head (← closed (← inferType h))
  let h ←
    if t.isAppOf ``HasSt then pure h
    else mkAppM ``has_sts #[h]
  let t := head (← closed (← inferType h))
  unless t.isAppOf ``HasSt && (← isDefEq K (t.getArg! 0)) do
    throwError "expected shadow fact K={K} t={t}"
  return (t.appArg!,h)

private def mkCtx (K : Expr) (hs : Array Expr) : MetaM Ctx := do
  let (n,args) ←
    if K.consumeMData.isAppOfArity ``Scale.R 1 then
      pure (``Sharp.residue_atom,#[K.consumeMData.appArg!])
    else if ← withReducibleAndInstances <| isDefEq K
        (← mkAppM ``Hy #[mkConst ``Real]) then
      pure (``Sharp.std_atom,#[])
    else pure (``Sharp.atom,#[K])
  return {
    K, atom := fun a => mkAppM n (args.push a)
    hints := ← hs.mapM (mkHint K)
  }

private def transform (c : Ctx) (e : Expr) : MetaM (Expr × Expr) := do
  let e ← closed e
  unless ← isProp e do throwError "expected proposition"
  let iff ← closed (← (prop c e).run' {})
  Meta.check iff .default
  let some (p,q) := (← closed (← inferType iff)).iff? | throwError "expected iff"
  unless ← isDefEq e p do throwError "mismatch; check operations/instances"
  return (q, ← mkAppM ``propext #[iff])

end ShadowPart

scoped syntax (name := shadowPartTac) &"shadow_part" ppSpace term:max
  (" [" term,* "]")? (" at " ident)? : tactic

open ShadowPart in
@[tactic shadowPartTac] def evalShadowPart : Tactic
  | `(tactic| shadow_part $K $[[$hs,*]]? $[at $x]?) => withMainContext do
    let hints := (hs.map (·.getElems)).getD #[]
    let c ← mkCtx (← closed (← runTermElab (Term.elabType K)))
      (← hints.mapM (fun h => do closed (← elabTerm h none)))
    let x ← x.mapM (getFVarId ·)
    liftMetaTactic fun g => do
      g.checkNotAssigned `shadow_part
      match x with
      | some i =>
        let (t,h) ← transform c (← i.getType)
        return [(← g.replaceLocalDecl i t h).mvarId]
      | none =>
        let (t,h) ← transform c (← g.getType)
        return [← g.replaceTargetEq t h]
  | _ => throwUnsupportedSyntax

end

end OAI.NumberTheory.RankCircuits.NSA
