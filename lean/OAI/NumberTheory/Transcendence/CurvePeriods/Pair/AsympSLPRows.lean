module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPCompile

/-!
# LP rows

This part of the compiler expands expressions as polynomials and packs each
constraint into one LP row (plus scaled versions if requested). Each monomial
is used as a separate LP variable.

We use integer-coefficient polynomials, including for rational arithmetic.
Inverses are treated as variables, and we add equations as needed to enable
cancellation (similar in spirit to linearizing monomial multiples in
Gröbner basis algorithms).
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

@[expose] public section
noncomputable section

theorem geScaleNN (a : ℝ) (x : Val) (ha : 0 ≤ a) (hx : GE x) : GE (scale a x) :=
  hx.mono fun _ h => h.mono fun _ hi => mul_nonneg ha hi

theorem gtScaleNN (a : ℝ) (x : Val) (ha : 0 ≤ a) (hx : GT x) : GE (scale a x) :=
  geScaleNN a x ha (gtGe _ hx)

def exactFam (x : Fam ℝ) : Val := fun _ => x

theorem okTimesNN (a : ℝ) (C : Cut) (x : Fam ℝ) (ha : 0 ≤ a)
    (h : C.OK x) : GE (upper C (times a x)) :=
  okRow _ _ (Cut.mul_nonneg ha h)

theorem notOkTimesNN (a : ℝ) (C : Cut) (x : Fam ℝ) (ha : 0 ≤ a)
    (h : ¬ C.OK x) : GE (exactFam (times a x)) :=
  .of_forall fun _ => (Cut.not_ok_pos h).mono fun _ hi => mul_nonneg ha hi.le

def cancelRow (x : Fam ℝ) (m : Val) : Val :=
  fun s => m s * (x⁻¹ * x - 1)

def nullRow (x : Fam ℝ) (m : Val) : Val :=
  fun s => m s * x⁻¹

theorem cancelProof (x : Fam ℝ) (m : Val) (h : ENe x 0) : EZ (cancelRow x m) :=
  .of_forall fun _ => h.mono fun _ hi =>
    mul_eq_zero_of_right _ (sub_eq_zero.mpr (inv_mul_cancel₀ hi))

theorem nullProof (x : Fam ℝ) (m : Val) (h : ¬ ENe x 0) : EZ (nullRow x m) :=
  .of_forall fun _ => (ev_not.mpr h).mono fun _ hi =>
    mul_eq_zero_of_right _ (inv_eq_zero.mpr (not_not.mp hi))

end
end

public meta section

namespace Rows

open Lean Meta
open PriceTac (body realType realBin? natLit?)
open OAI.NumberTheory.Transcendence.Arith.Scl

abbrev PolyExpr := Lean.Grind.CommRing.Expr
abbrev Mon := Lean.Grind.CommRing.Mon
abbrev Poly := Lean.Grind.CommRing.Poly

/-- Row with certification data.

`prove` takes a proof of the gate and gives a proof of GE, GT or EZ
(as appropriate) on the value expression `val`. `pol` denotes this
expression as a polynomial. -/
structure Compiled where
  row : Engine.Row
  pol : PolyExpr
  val : Expr
  prove : Expr → Expr
  deriving Inhabited

inductive Variable where
  | term (x : Expr)
  | proxy (c : Expr)
  deriving BEq, Hashable, Inhabited

/-- Expression in binders s (Tests) and i (Step). -/
def Variable.expr : Variable → Expr
  | .term x => body x
  | .proxy c => mkApp3 (mkConst ``K) c (.bvar 1) (.bvar 0)

structure Reified where
  pol : PolyExpr
  /-- A guard to avoid large expansion -/
  size : Nat := 1
  deriving Inhabited

structure Inverse where
  x : Expr
  polynomial : PolyExpr
  lead : Option Mon
  gate : Engine.Lit

structure Store where
  vars : Array Variable := #[]
  varIds : Std.HashMap Variable Nat := {}
  caching : Std.HashMap Expr Reified := {}
  inverses : Std.HashMap Nat Inverse := {}
  mons : Array Mon := #[]
  monIds : Std.HashMap Mon Nat := {}
  rows : Array Compiled := #[]

private abbrev M := StateRefT Store Compile

private def variableId (v : Variable) : M Nat := do
  if let some i := (← get).varIds[v]? then return i
  modifyGet fun s =>
    let i := s.vars.size
    (i, {s with vars := s.vars.push v, varIds := s.varIds.insert v i})

private def leading : Poly → Option Mon
  | .num 0 => none
  | .num _ => some .unit
  | .add _ m _ => some m

private def inverse (i : Nat) (x : Expr) (polynomial : PolyExpr) : M Unit := do
  if (← get).inverses.contains i then return
  let k ← (Atom.ne x famZero).keyed
  if let some id := (← getThe SLP.State).ids[k]? then
    let lead := leading polynomial.toPoly
    modify fun s => {s with inverses := s.inverses.insert i ⟨x,polynomial,lead,2*id⟩}

private def marginPoly : PolyExpr := .num 1099511627776

private partial def reify (e : Expr) : M Reified := do
  if let some r := (← get).caching[e]? then return r
  let asVar (_ : Unit) := do return ← variableId (.term (← key (fam e)))
  let atom (_ : Unit) : M Reified := do return {pol := .var (← asVar ())}
  let r ← withIncRecDepth do
    if e.isConstOf ``margin then return {pol := marginPoly}
    if let some n := e.nat? then return {pol := .num n}
    if let some (a,b) := realBin? e ``HAdd.hAdd then
      let x ← reify a
      let y ← reify b
      return ⟨.add x.pol y.pol, x.size + y.size⟩
    if let some (a,b) := realBin? e ``HSub.hSub then
      let x ← reify a
      let y ← reify b
      return ⟨.sub x.pol y.pol, x.size + y.size⟩
    if let some (a,b) := realBin? e ``HMul.hMul then
      let x ← reify a
      let y ← reify b
      let sz := x.size * y.size + x.size + y.size
      if sz ≤ 256 then return ⟨.mul x.pol y.pol, sz⟩
    match_expr (meta := false) e with
    | Neg.neg _ _ a =>
      let x ← reify a
      return ⟨.neg x.pol, x.size+1⟩
    | Inv.inv _ _ a =>
      let x ← reify a
      let i ← asVar ()
      inverse i (fam a) x.pol
      return {pol := .var i}
    | HPow.hPow α β _ _ a b =>
      if α == realType && β.isConstOf ``Nat then
        if let some k := natLit? b then
          if k ≤ 4 then
            let x ← reify a
            let sz := if k < 2 then x.size+1 else (x.size+1)^k
            if sz ≤ 256 then return ⟨.pow x.pol k, sz⟩
      atom ()
    | Nat.cast _ _ n =>
      if let some k := natLit? n then return {pol := .natCast k}
      atom ()
    | Int.cast _ _ z =>
      if let some k := z.int? then return {pol := .intCast k}
      atom ()
    | _ => atom ()
  if r.size > 1024 then throwError "scale_lp: large polynomial"
  modify fun s => {s with caching := s.caching.insert e r}
  return r

private def asPolynomial (x : Expr) : M Reified :=
  reify (body x)

private def proxy (c : Expr) : M PolyExpr := do
  return .var (← variableId (.proxy (← key c)))

/-! ## Build row vectors -/

private def monId (m : Mon) : M Nat := do
  if let some i := (← get).monIds[m]? then return i
  if (← get).mons.size > 32768 then throwError "scale_lp: too many LP variables"
  modifyGet fun s =>
    let i := s.mons.size
    (i, {s with mons := s.mons.push m, monIds := s.monIds.insert m i})

private def vector (acc : Simplex.Form) : Poly → M Simplex.Form
  | .num 0 => return acc
  | .num k => do return (← monId .unit, k) :: acc
  | .add k m p => do vector ((← monId m, k) :: acc) p

private def emit (l : Engine.Lit) (rel : Rel) (pol : PolyExpr)
    (val : Expr) (prove : Expr → Expr) : M Unit := do
  let form ← vector [] pol.toPoly
  if form.isEmpty && rel != .lt then return
  if form.length > 1024 then throwError "scale_lp: long row"
  modify fun s => {s with rows := s.rows.push ⟨⟨l,rel,form⟩,pol,val,prove⟩}

/-! ## Compile gated rows

For strict constraints at cuts, use a margin (see Proxy). Multipliers are
static reals. We can apply them to both exact and cut-relative inequalities.
-/

private structure Factor extends Multiplier where
  pol : PolyExpr
  terms : Nat

private def reifyMultiplier (m : Multiplier) : M Factor := do
  let r ← reify m.val
  return ⟨m, r.pol, count r.pol.toPoly⟩
where
  count : Poly → Nat
  | .num _ => 1
  | .add _ _ p => count p + 1

private def exactRow (ms : Array Factor) (l : Engine.Lit) (rel : Rel)
    (u v : Reified) (val : Expr) (fn : Expr) : M Unit := do
  let pol := Lean.Grind.CommRing.Expr.sub u.pol v.pol
  emit l rel pol val (mkApp fn)
  for m in ms do
    if m.terms * (u.size + v.size) > 2048 then continue
    let tag := if !m.strict && rel == .lt then .le else rel
    emit l tag (.mul m.pol pol) (mkApp2 (mkConst ``scale) m.val val) fun h =>
      match rel with
      | .le =>
        let name := if m.strict then ``geScale else ``geScaleNN
        mkApp4 (mkConst name) m.val val m.proof (mkApp fn h)
      | .lt =>
        let name := if m.strict then ``gtScale else ``gtScaleNN
        mkApp4 (mkConst name) m.val val m.proof (mkApp fn h)
      | .eq => mkApp3 (mkConst ``ezScale) m.val val (mkApp fn h)

private def cutRows (l : Engine.Lit) (u k : PolyExpr)
    (c x yes no : Expr) (strict := true) : M Unit := do
  emit l .le (.sub k u) (mkApp2 (mkConst ``upper) c x) (mkApp yes)
  if strict then
    emit (l+1) .lt (.sub u (.mul marginPoly k))
      (mkApp2 (mkConst ``lower) c x) (mkApp no)
  else
    emit (l+1) .le u (mkApp (mkConst ``exactFam) x) (mkApp no)

private def compileAtom (ms : Array Factor) (l : Engine.Lit) : Atom → M Unit
  | .le x y => do
    let u ← asPolynomial x
    let v ← asPolynomial y
    exactRow ms l .le v u
      (mkApp2 (mkConst ``sub) y x) (mkApp2 (mkConst ``leRow) x y)
    exactRow ms (l+1) .lt u v
      (mkApp2 (mkConst ``sub) x y) (mkApp2 (mkConst ``notLeRow) x y)
  | .ne x y => do
    exactRow ms (l+1) .eq (← asPolynomial x) (← asPolynomial y)
      (mkApp2 (mkConst ``sub) x y) (mkApp2 (mkConst ``notNeRow) x y)
  | .ok c x => do
    let u ← asPolynomial x
    let k ← proxy c
    cutRows l u.pol k c x (mkApp2 (mkConst ``okRow) c x) (mkApp2 (mkConst ``notOkRow) c x)
    for m in ms do
      if m.terms * u.size > 2048 then continue
      let yes := if m.strict then ``okTimes else ``okTimesNN
      let no := if m.strict then ``notOkTimes else ``notOkTimesNN
      cutRows l (.mul m.pol u.pol) k c (mkApp2 (mkConst ``times) m.val x)
        (mkApp4 (mkConst yes) m.val c x m.proof)
        (mkApp4 (mkConst no) m.val c x m.proof) m.strict
  | .incl c d => do
    let u ← proxy c
    let v ← proxy d
    emit l .le (.sub v u) (mkApp2 (mkConst ``incline) c d)
      (mkApp3 (mkConst ``inclRow) c d)
    emit (l+1) .lt (.sub u (.mul marginPoly v)) (mkApp2 (mkConst ``sep) c d)
      (mkApp3 (mkConst ``notInclRow) c d)

/-! ## Cancellation with inverses

If a monomial seen by LP is divisible by the leading monomial of a
cancellation equation `x⁻¹ * x = 1`, add the equation multiplied up
so as to eliminate that monomial. Use `x⁻¹ = 0` in the case x vanishes.

Here the leading monomial in the non-vanishing case is `x⁻¹` times the
leading monomial of x; we treat `x⁻¹` as just another variable.
Added monomials normally become smaller in graded reverse lexicographic
order, making this simple process very effective for rational (and often
symbolic) coefficients in modest-degree expressions.
-/

private def divide? : Mon → Mon → Option Mon
  | m, .unit => some m
  | .unit, .mult .. => none
  | .mult p m, .mult q d => do
    if p.x < q.x then return .mult p (← divide? m (.mult q d))
    if p.x != q.x || p.k < q.k then return ← none
    let tail ← divide? m d
    if p.k == q.k then return tail
    else return .mult {p with k := p.k-q.k} tail

def asVal (e : Expr) : Expr :=
  .lam `s (mkConst ``Tests) (famAt e) .default
where
  -- Step binder inside test-set binder
  famAt e := PriceTac.family e

private def monVars : Mon → List Nat
  | .unit => []
  | .mult p m => p.x :: monVars m

private def monValue (m : Mon) : M (PolyExpr × Expr) := do
  let (p,e) := go (← get).vars m
  return (p, asVal e)
where
  go (vars : Array Variable) : Mon → PolyExpr × Expr
    | .unit => (.num 1, one)
    | .mult p m =>
      let x := vars[p.x]!.expr
      let step := fun (q, y) => (Lean.Grind.CommRing.Expr.mul (.var p.x) q, mul x y)
      if m == .unit then Nat.repeat step (p.k-1) (.var p.x,x)
      else Nat.repeat step p.k (go vars m)

private def reduce (m : Mon) : M Unit := do
  for i in monVars m do
    let some inv := (← get).inverses[i]? | continue
    let some n := divide? m (.ofVar i) | continue
    let (p,val) ← monValue n
    emit (Engine.neg inv.gate) .eq (.mul p (.var i))
      (mkApp2 (mkConst ``nullRow) inv.x val)
      (mkApp3 (mkConst ``nullProof) inv.x val)
    if let some d := inv.lead then
      if let some n' := divide? n d then
        let (p',val') ← monValue n'
        emit inv.gate .eq (.mul p' (.sub (.mul (.var i) inv.polynomial) (.num 1)))
          (mkApp2 (mkConst ``cancelRow) inv.x val')
          (mkApp3 (mkConst ``cancelProof) inv.x val')

private def generateRows : M Unit := do
  let ms ← (← getThe SLP.State).multipliers.mapM reifyMultiplier
  for a in (← getThe SLP.State).atoms, i in [: (← getThe SLP.State).atoms.size] do
    Core.checkSystem "scale row generation"
    compileAtom ms (2*i) a
  unless (← get).inverses.isEmpty do
    let mut i := 0
    while i < (← get).mons.size do
      Core.checkSystem "scale inverses"
      reduce (← get).mons[i]!
      i := i+1

def generate : Compile Store :=
  (·.2) <$> generateRows.run {}

end Rows

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP
