module

public import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
public meta import OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
public meta import Lean.Elab.Tactic.ElabTerm

/-!
# Slack bound tactic for the tensor-network diagonal

Implementation: the two passes `proveIneq`, direct and log, recursively
construct certificates for coarse upper bounds on the LHS and lower bounds
on the RHS. Bounds in direct mode are single monomials `c*T^t*B(b)*N^n`;
in log mode two to the power of such a monomial. See `Cert`, `G`.
The `derive` procedure handles operations on naturals (shallow pattern
matching plus unfolding), whole constant subexpressions where needed, and
`Scale` projections. Also provided are hints on compound expressions or
variables. The output is an ordinary proof term, using in particular the
monomial comparison rules in BoundCore.
-/

namespace OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore

public meta section

open Lean Elab Meta Tactic

/-- A leaf bound to use (supplied hypothesis or lemma). -/
private structure Hint where
  up : Bool
  x : Expr
  y : Expr
  le : Expr

/-- Proof of `R upper x z`, where `z` is `v s gr` if in direct mode,
`2^(v s gr)` in logarithmic mode. -/
private structure Cert where
  x : Expr
  gr : G
  pr : Expr
deriving Inhabited

private def app (n : Name) (args : Array Expr) := mkAppN (mkConst n) args

private def lit (n : Nat) := mkRawNatLit n

private def truth : Expr :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``true)

private def ge (g : G) := app ``G.mk #[lit g.n, lit g.b, lit g.t, lit g.c]

private def ve (s : Expr) (log : Bool) (g : G) : Expr :=
  let v := app ``v #[s, ge g]
  if log then app ``Nat.pow #[lit 2, v] else v

private def sameDeg (a b : G) : Bool :=
  a.coef 0 == b.coef 0

private def lexLE (a b : G) : Bool :=
  if a.c == 0 then true else if b.c == 0 then false
  else if a.n != b.n then a.n < b.n
  else if a.b != b.b then a.b < b.b
  else if a.t != b.t then a.t < b.t
  else a.c ≤ b.c

private def fmtN (n : Nat) : String :=
  let k := n.log2
  if k ≤ 100 then toString n else s!"~2^{k}"

private def fmt (a : G) : String :=
  s!"(N^{fmtN a.n} · B({fmtN a.b}) · T^{fmtN a.t} · {fmtN a.c})"

private def cmp (s : Expr) (log strict : Bool) (a b : G) : MetaM Expr := do
  let x := ve s log a
  let y := ve s log b
  if !strict && a == b then return app ``Nat.le_refl #[x]
  if dom a b then
    let mut h := app ``lt_of_dom #[s, ge a, ge b, truth]
    if log then h := app ``two_lt #[ve s false a, ve s false b, h]
    if strict then return h
    return app ``Nat.le_of_lt #[x, y, h]
  if !strict && a.c == 0 && b.c == 0 then
    let h := app ``le_of_zeros #[s, ge a, ge b]
    if log then return app ``R_two #[toExpr true, ve s false a, ve s false b, h]
    return h
  throwError "not enough slack comparing {fmt a} to {fmt b}"

private structure Mode where
  s : Expr
  log : Bool
  up : Bool

private def Mode.v (m : Mode) (a : G) : Expr := ve m.s m.log a

private def changeGrade (m : Mode) (a : Cert) (g : G) : MetaM Cert := do
  if a.gr == g then return a
  let h ← if m.up then cmp m.s m.log false a.gr g else cmp m.s m.log false g a.gr
  return ⟨a.x, g, app ``R_trans #[toExpr m.up, a.x, m.v a.gr, m.v g, a.pr, h]⟩

private def trans (m : Mode) (x h : Expr) (a : Cert) : Cert :=
  ⟨x, a.gr, app ``R_trans #[toExpr m.up, x, a.x, m.v a.gr, h, a.pr]⟩

private def unitCoef (m : Mode) (a : Cert) : MetaM Cert :=
  if a.gr.c ≤ 1 then pure a
  else if m.up then changeGrade m a {a.gr with c := 1, t := a.gr.t + 1}
  else changeGrade m a (a.gr.coef 1)

private def trim (m : Mode) (a : Cert) : MetaM Cert :=
  if a.gr.c.log2 > 6000 then unitCoef m a else pure a

private def align (m : Mode) (a b : Cert) : MetaM (Cert × Cert) := do
  if sameDeg a.gr b.gr then return (a,b)
  let newCoef (c : Nat) := if c == 0 || !m.up then 0 else 1
  if lexLE a.gr b.gr then
    return (← changeGrade m a (b.gr.coef (newCoef a.gr.c)), b)
  else
    return (a, ← changeGrade m b (a.gr.coef (newCoef b.gr.c)))

private def ofEq (m : Mode) (x : Expr) (g : G) (e : Expr) : Cert :=
  ⟨x, g, app ``R_of_eq #[toExpr m.up, x, m.v g, e]⟩

private def litDirect (s : Expr) (up : Bool) (x : Expr) (c : Nat) : Cert :=
  ofEq ⟨s,false,up⟩ x ⟨0,0,0,c⟩ (app ``v_lit #[s, lit c])

private def litCert (m : Mode) (x : Expr) (c : Nat) : MetaM Cert := do
  if !m.log then return litDirect m.s m.up x c
  if m.up then
    let z := if c ≤ 1 then 0 else (c-1).log2+1
    if z ≤ 5000 then
      return ⟨x, ⟨0,0,0,z⟩, app ``L_lit_hi #[m.s, lit c, lit z, truth]⟩
    return ⟨x, ⟨0,0,0,c⟩, app ``L_lit_hi' #[m.s, lit c]⟩
  else
    if c == 0 then throwError "cannot take lower bound on log(0)"
    let z := min c.log2 5000
    return ⟨x, ⟨0,0,0,z⟩, app ``L_lit_lo #[m.s, lit c, lit z, truth]⟩

private def addGrades (m : Mode) (x : Expr) (a b : Cert) : MetaM Cert := do
  let (a,b) ← align m a b
  let pr := app (if m.log then ``L_mul else ``R_add)
    #[m.s, toExpr m.up, a.x, b.x, ge a.gr, lit a.gr.c, lit b.gr.c, a.pr, b.pr]
  return ⟨x, a.gr.coef (a.gr.c+b.gr.c), pr⟩

private inductive View where
| lit (c : Nat)
| add (x y : Expr)
| mul (x y : Expr)
| pow (x y : Expr)
| sub (x y : Expr)
| div (x y : Expr)
| max (x y : Expr)
| B (s i : Expr)
| T (s : Expr)
| N (s : Expr)
| step (x : Expr)
| other

/-- A single unfolding or head reduction (avoid calling whnf on a
potentially enormous arithmetic expression). -/
private def step? (e : Expr) : MetaM (Option Expr) := e.withApp fun f as => do
  match f with
  | .letE _ _ v b _ => return some (mkAppN (b.instantiate1 v) as)
  | .mdata _ b => return some (mkAppN b as)
  | .lam .. => return if as.isEmpty then none else some e.headBeta
  | .fvar id => return (← id.getDecl).value? |>.map (mkAppN · as)
  | .const .. => delta? e
  | .proj .. => return (← reduceProj? f).map (mkAppN · as)
  | _ => return none

private def view (x : Expr) : MetaM View := do
  if let some n := x.nat? <|> x.rawNatLit? then return .lit n
  match_expr x with
  | HAdd.hAdd _ _ _ _ a b => return .add a b
  | HMul.hMul _ _ _ _ a b => return .mul a b
  | HPow.hPow _ _ _ _ a b => return .pow a b
  | HSub.hSub _ _ _ _ a b => return .sub a b
  | HDiv.hDiv _ _ _ _ a b => return .div a b
  | Max.max _ _ a b => return .max a b
  | Nat.add a b => return .add a b
  | Nat.mul a b => return .mul a b
  | Nat.pow a b => return .pow a b
  | Nat.sub a b => return .sub a b
  | Nat.div a b => return .div a b
  | Nat.succ a => return .add a (lit 1)
  | Nat.zero => return .lit 0
  | Scale.B s i => return .B s i
  | Scale.T s => return .T s
  | Scale.N s => return .N s
  | _ =>
    if let some x' ← step? x then return .step x'
    return .other

private partial def num? (x : Expr) : MetaM (Option Nat) := withIncRecDepth do
  -- In-kernel natural-number reduction has restrictions with fvars;
  -- stay on the safe side for big constants.
  if x.hasFVar then return none
  checkSystem "diag_bound"
  let f (op : Nat → Nat → Nat) (a b : Expr) : MetaM (Option Nat) := do
    let some c ← num? a | return none
    let some d ← num? b | return none
    if c.log2 + d.log2 > 200000 then return none
    return some (op c d)
  match ← view x with
  | .lit c => return some c
  | .step x' => num? x'
  | .add a b => f (·+·) a b
  | .mul a b => f (·*·) a b
  | .sub a b => f (·-·) a b
  | .div a b => f (·/·) a b
  | .max a b => f max a b
  | .pow a b =>
    let some c ← num? a | return none
    let some d ← num? b | return none
    if d > 6000 || (c.log2+1)*d > 200000 then return none
    return some (c^d)
  | _ => return none

private def num (x : Expr) : MetaM Nat := do
  let some n ← num? x
    | throwError "expected evaluable constant here: {x}"
  return n

private def topPair (m : Mode) (a b : Cert) : MetaM (Cert × Cert) := do
  if lexLE a.gr b.gr then return (← changeGrade m a b.gr, b)
  return (a, ← changeGrade m b a.gr)

private def logAdd (m : Mode) (x : Expr) (a b : Cert) : MetaM Cert := do
  let (a,b) ← topPair m a b
  let y := ve m.s false a.gr
  let z := app ``Nat.add #[y,lit 1]
  let h := app ``L_add #[a.x,b.x,y,a.pr,b.pr]
  let d ← addGrades {m with log := false} z
    ⟨y,a.gr,app ``Nat.le_refl #[y]⟩ (litDirect m.s true (lit 1) 1)
  return trans m x h
    ⟨app ``Nat.pow #[lit 2,z],d.gr,app ``R_two #[toExpr true,z,ve m.s false d.gr,d.pr]⟩

private abbrev M := StateRefT (Std.HashMap (Bool × Bool × Expr) (Option Cert)) MetaM

private def either (m : Mode) (x : Expr) (pa pb : Expr) (a b : M Cert) : M Cert := do
  let a? ← try some <$> a catch _ => pure none
  match a? with
  | none => return trans m x pb (← b)
  | some a =>
    let b? ← try some <$> b catch _ => pure none
    if let some b := b? then
      if lexLE a.gr b.gr then return trans m x pb b
    return trans m x pa a

private def clean (x : Expr) := x.cleanupAnnotations.headBeta.cleanupAnnotations

private def fromScale (m : Mode) (x : Expr) (f : Name) (i : Nat := 0) : Cert :=
  if f == ``Scale.B then
    if m.log then ofEq m x ⟨0,0,1,i⟩ (app ``L_B #[m.s,lit i])
    else ofEq m x ⟨0,i,0,1⟩ (app ``v_B #[m.s,lit i])
  else if f == ``Scale.N then
    if m.log then ofEq m x ⟨0,1000000,0,1⟩ (app ``L_N #[m.s])
    else ofEq m x ⟨1,0,0,1⟩ (app ``v_N #[m.s])
  else
    if m.log then
      if m.up then ⟨x,⟨0,0,1,1⟩,app ``L_T #[m.s]⟩
      else ⟨x,⟨0,0,0,0⟩,app ``L_T_lo #[m.s]⟩
    else ofEq m x ⟨0,0,1,1⟩ (app ``v_T #[m.s])

private def checkScale (m : Mode) (s : Expr) : MetaM Unit := do
  unless ← isDefEq s m.s do throwError "scale mismatch"

mutual

private partial def derive (hs : Array Hint) (m : Mode) (x : Expr) : M Cert :=
  withIncRecDepth do
    let x := clean x
    let k := (m.up, m.log, x)
    if let some oc := (← get).get? k then
      let some c := oc | throwError "recursion or cached failure at {x}"
      return c
    modify (·.insert k none)
    let c ← trim m (← deriveCore hs m x)
    modify (·.insert k (some c))
    return c

private partial def deriveCore (hs : Array Hint) (m : Mode) (x : Expr) : M Cert := do
  checkSystem "diag_bound"
  if let some h := hs.find? (fun h => h.up == m.up && (if m.up then h.x else h.y) == x) then
    return trans m x h.le (← derive hs m (if m.up then h.y else h.x))
  match ← view x with
  | .lit c => litCert m x c
  | .step y =>
    let a ← derive hs m y
    return {a with x}
  | .B s i =>
    checkScale m s
    return fromScale m x ``Scale.B (← num i)
  | .N s =>
    checkScale m s
    return fromScale m x ``Scale.N
  | .T s =>
    checkScale m s
    return fromScale m x ``Scale.T
  | .add y z =>
    if !m.log then
      -- For lower bounds use both summands, too.
      return ← addGrades m x (← derive hs m y) (← derive hs m z)
    if !m.up then
      return ← either m x
        (app ``Nat.le_add_right #[y,z]) (app ``Nat.le_add_left #[z,y])
        (derive hs m y) (derive hs m z)
    logAdd m x (← derive hs m y) (← derive hs m z)
  | .mul y z =>
    let a ← derive hs m y
    let b ← derive hs m z
    if m.log then addGrades m x a b
    else return ⟨x, a.gr.mul b.gr, app ``R_mul
      #[m.s, toExpr m.up, y,z, ge a.gr, ge b.gr,a.pr,b.pr]⟩
  | .pow y z =>
    if m.log then
      let a ← derive hs m y
      let b ← derive hs {m with log := false} z
      return ⟨x, a.gr.mul b.gr, app ``L_pow
        #[m.s, toExpr m.up, y,z, ge a.gr, ge b.gr,a.pr,b.pr]⟩
    else
      let k ← num z
      if k > 6000 then throwError "exponent exceeds cap in direct mode"
      let a ← derive hs m y
      let a ← if k * (a.gr.c.log2+1) > 15000 then unitCoef m a else pure a
      return ⟨x, a.gr.pow k, app ``R_pow #[m.s,toExpr m.up,y,lit k,ge a.gr,a.pr]⟩
  | .max y z =>
    if !m.up then
      return ← either m x
        (app ``Nat.le_max_left #[y,z]) (app ``Nat.le_max_right #[y,z])
        (derive hs m y) (derive hs m z)
    let (a,b) ← topPair m (← derive hs m y) (← derive hs m z)
    return ⟨x,a.gr,app ``Nat.max_le_of_le_of_le #[y,z,m.v a.gr,a.pr,b.pr]⟩
  | .sub y z =>
    if let some c ← num? x then return ← litCert m x c
    if m.up then return trans m x (app ``Nat.sub_le #[y,z]) (← derive hs m y)
    throwError "cannot bound difference below {x}"
  | .div y z =>
    if let some c ← num? x then return ← litCert m x c
    if m.up then return trans m x (app ``Nat.div_le_self #[y,z]) (← derive hs m y)
    throwError "cannot bound quotient below {x}"
  | .other => throwError "unsupported term {x}"

end

private def ineq (e : Expr) : MetaM (Bool × Expr × Expr) := do
  let r ← match_expr clean e with
  | LE.le _ _ x y => pure (false,x,y)
  | LT.lt _ _ x y => pure (true,x,y)
  | GE.ge _ _ x y => pure (false,y,x)
  | GT.gt _ _ x y => pure (true,y,x)
  | Nat.le x y => pure (false,x,y)
  | Nat.lt x y => pure (true,x,y)
  | _ => throwError "expected Nat inequality, got {e}"
  unless ← isDefEq (← inferType r.2.1) (mkConst ``Nat) do
    throwError "expected Nat inequality, got {e}"
  return r

private def proveIneq (hs : Array Hint) (s : Expr) (log strict : Bool) (x y : Expr) :
    MetaM Expr := do
  let (pr, _) ← StateRefT'.run (s := ({} : Std.HashMap _ _)) do
    let a ← derive hs ⟨s,log,true⟩ x
    let b ← derive hs ⟨s,log,false⟩ y
    let h ← cmp s log strict a.gr b.gr
    let x' := ve s log a.gr
    let y' := ve s log b.gr
    if strict then
      return app ``Nat.lt_of_le_of_lt #[x,x',y,a.pr,
        app ``Nat.lt_of_lt_of_le #[x',y',y,h,b.pr]]
    return app ``Nat.le_trans #[x,x',y,a.pr,app ``Nat.le_trans #[x',y',y,h,b.pr]]
  return pr

/--
`diag_bound s [h₁, h₂, ...]` attempts a slack `Nat` growth comparison.

* Goal: ≤ or <, no metavariables. `s` is the scale.
* Hints (brackets optional if none): inequalities. Used for upper bounds
  by matching the pertinent side **syntactically** (first match). Strictness ignored.
  Do not introduce cycles. Additional list for lower bounds:
  `diag_bound s [upperHint₁, ...] [lowerHint₁, ...]`.
* Plus, times, small natural powers, max. `s.B i` with `i` closed evaluable, `s.T`, `s.N`.
  Subtraction and division: coarse upper bound unless constant.
  Unfolds definitions (so keep the goal tidy, all extra terms covered by hints).
  Fallback via bounding log of both sides; hence also handles some exponentials.
* Coarse lexicographic monomial arithmetic, so allow plenty of slack.
  If there are large common factors (especially with the fallback), consider
  cancelling first.
* Use only on ordinary natural arithmetic. E.g., if a notation like `x^k`
  uses other types or nonstandard instances, may yield a kernel type error.
  Suggest file-local `set_option exponentiation.threshold 6000` to help
  definitional equality checks *during elaboration* of statements involving
  large concrete numbers like `10^1000`. As throughout, keep concrete numbers
  (after unfolding) modest in bit-size, and take care around unary recursion.
  In particular aim to keep any huge concrete arithmetic subexpressions
  (including B indices) syntactically closed, to mitigate defeq risks.
-/
syntax (name := diagBound) "diag_bound " term:max (" [" term,* "]" (" [" term,* "]")?)? : tactic

elab_rules : tactic
  | `(tactic| diag_bound $s $[[$hs,*] $[[$ls,*]]?]?) =>
      closeMainGoalUsing `diagBound fun goal _ => do
        let goal ← instantiateMVars goal
        if goal.hasMVar then throwError "expected goal without metavariables"
        let (strict,x,y) ← ineq goal
        let scale ← elabTermEnsuringType s (some (mkConst ``Scale))
        let scale ← instantiateMVars scale
        if scale.hasMVar then throwError "unexpected metavariable in scale"
        let elabHints (up : Bool) (ts : Array Term) : TacticM (Array Hint) :=
          ts.mapM fun t => do
            let h ← instantiateMVars (← elabTerm t none)
            if h.hasMVar then throwErrorAt t "unexpected metavariable in hint"
            let ty ← instantiateMVars (← inferType h)
            let (strict,x,y) ← ineq ty
            return ⟨up, clean x, clean y, if strict then app ``Nat.le_of_lt #[x,y,h] else h⟩
        let uh ← elabHints true ((hs.map (·.getElems)).getD #[])
        let lh ← elabHints false ((ls.join.map (·.getElems)).getD #[])
        let hints := uh ++ lh
        try
          proveIneq hints scale false strict x y
        catch a =>
          try proveIneq hints scale true strict x y
          catch b => throwError "diag_bound failed. Direct: {a.toMessageData}\nLog: {b.toMessageData}"

end

end OAI.NumberTheory.Transcendence.Tensor.Diagonal.BoundCore
