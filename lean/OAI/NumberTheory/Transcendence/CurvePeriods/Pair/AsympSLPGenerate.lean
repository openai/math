module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Pair.AsympSLPCompile

/-!
# Generating rule instances

Take closure of the terms to reason about, and compile each of our inference
rules to clauses. We separate a cheaper core from stronger but more costly
reasoning (e.g. two-way bridges across each anchor).
-/

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP

public section
open Real

section
variable (x y : Fam ℝ)

theorem reverseAdd :
    (x ≪[base] x+y ∨ x ≪[base] y) ∧ (y ≪[base] x+y ∨ y ≪[base] x) := by
  constructor
  · by_cases h : x ≪[base] y
    · exact .inr h
    left
    price [h, always (add_sub_cancel_right x y)]
  · by_cases h : y ≪[base] x
    · exact .inr h
    left
    price [h, always (add_sub_cancel_left x y)]

theorem reverseSub :
    (x ≪[base] x-y ∨ x ≪[base] y) ∧ (y ≪[base] x-y ∨ y ≪[base] x) := by
  simpa [sub_eq_add_neg, Price] using reverseAdd x (-y)

theorem gapLink :
    Large x → Large y →
      (power x ≤ subpower y → big x ≤ little y ∧ x ≪≪[base] y) ∧
      (power x ≤ subpower y ↔ (subpower y).OK (log x)) := by
  intro hx hy
  refine ⟨fun h => ?_, ⟨fun h => h _ (power_ok_log x), hx.power_le⟩⟩
  have s := (Gap.split ⟨hx,hy,h⟩)
  exact ⟨s.le, s.saving⟩

end

theorem logSlow (x : Fam ℝ) :
    base ≤ little x ∧
    (Large x → ¬ (little x).OK x ∧ (little x).OK (log x)) :=
  ⟨base_le _, fun h => ⟨h.not_little, h.power_le_little _ (power_ok_log _)⟩⟩

theorem logSlowMag (x : Fam ℝ) :
    base ≤ little |x| ∧
    (Large |x| → ¬ (little |x|).OK |x| ∧ (little |x|).OK (log x)) := by
  simpa only [log_abs] using logSlow |x|

open PriceProof (NN NZ)

theorem zpowFacts (x : Fam ℝ) (n : Fam ℤ) :
    (NN x → NN (x^n)) ∧
    (NZ (x^n) ↔ NZ ↑n → NZ x) ∧
    Ev (log (x^n) = n * log x) := by
  refine ⟨fun h => h.mono fun _ hi => zpow_nonneg hi _, ?_, always (log_zpow ..)⟩
  unfold PriceProof.NZ
  rw [← ev_imp]
  refine Filter.eventually_congr (always ?_)
  intro
  by_cases hn : n = 0
  · simp [hn]
  by_cases hx : x = 0
  · simp [hx, zero_zpow _ hn, hn]
  · exact iff_of_true (zpow_ne_zero _ hx) (fun _ => hx)

private theorem twoSided (C : Cut) (x : Fam ℝ) :
    C.OK x ∧ C.OK (-x) ↔ C.OK |x| := by
  constructor
  · rintro ⟨h,h'⟩
    rcases ev_or.mp (always (abs_choice x)) with he|he
    · exact C.mono (he.mono fun _ hi => hi.le) h
    · exact C.mono (he.mono fun _ hi => hi.le) h'
  · exact fun h => ⟨C.mono (always (le_abs_self _)) h, C.mono (always (neg_le_abs _)) h⟩

theorem twoBase (x : Fam ℝ) :
    base.OK x ∧ base.OK (-x) ↔ base.OK (log x) := by
  rw [twoSided, baseBridge]

theorem twoSmall (C : Cut) (s : Fam ℝ) (P : Prop) (h : Small C s P) (x : Fam ℝ) :
    C.OK x ∧ C.OK (-x) ↔ (P → NZ x → ¬ base.OK (log s - log x)) := by
  rw [twoSided, smallBridge C s P h]

theorem twoBig (C : Cut) (s : Fam ℝ) (P : Prop) (h : Big C s P) (x : Fam ℝ) :
    C.OK x ∧ C.OK (-x) ↔ (P → NZ x → base.OK (log x - log s)) := by
  rw [twoSided, bigBridge C s P h]

theorem natRound (x y : Fam ℕ) :
    ¬ ELe ↑x ↑y → ELe ((y:ℝ) + 1) ↑x := by
  intro hn
  filter_upwards [ev_not.mpr hn] with i hi
  exact_mod_cast (Nat.succ_le_of_lt (Nat.cast_lt.mp (not_le.mp hi)))

theorem intRound (x y : Fam ℤ) :
    ¬ ELe ↑x ↑y → ELe ((y:ℝ) + 1) ↑x := by
  intro hn
  filter_upwards [ev_not.mpr hn] with i hi
  exact_mod_cast (Int.add_one_le_iff.mpr (Int.cast_lt.mp (not_le.mp hi)))

end

public meta section

/-!
### Rule generation

`rule name args` means to instantiate a lemma and compile to clauses.
Appending `true` requests *also* to collect, i.e., look at the resulting
formula and make requests for more rule generation — only do this
selectively, of course, as we don't want to close our set of terms
under e.g. taking logarithms! For instance, we use it on `natAdd` to
look at casts of the summands and at their sum.

Most generation is driven by two collections:

* terms: families of reals that we'll be reasoning about (also usually
  reasoning about their logs);
* cuts: cuts of interest (primarily those appearing in the user input).
-/

open Lean Meta

open PriceTac (body realType realBin? natLit?)
open Qq

private def term (e : Expr) : Compile Expr := do
  let x := fam e
  request (.term x)
  return x

private def castInt : Expr := q((Int.cast : ℤ → ℝ))
private def castNat : Expr := q((Nat.cast : ℕ → ℝ))

/-- Recognizer for homogeneous binaries. -/
private def bin? (e : Expr) (op ty : Name) : Option (Expr × Expr) :=
  if e.isAppOfArity op 6 && (e.getArg! 0).isConstOf ty && (e.getArg! 1).isConstOf ty then
    some (fam (e.getArg! 4), fam (e.getArg! 5))
  else none

private def natCast (n : Expr) : Compile Unit := do
  rule ``natFacts #[fam n]
  if let some (a,b) := bin? n ``HAdd.hAdd ``Nat then rule ``natAdd #[a,b] true
  else if let some (a,b) := bin? n ``HMul.hMul ``Nat then rule ``natMul #[a,b] true
  else if let some (a,b) := bin? n ``HPow.hPow ``Nat then rule ``natPow #[a,b] true
  else if let some (a,b) := bin? n ``HSub.hSub ``Nat then rule ``natSub #[a,b] true
  else
    match_expr (meta := false) n with
    | Nat.succ a => rule ``natSucc #[fam a] true
    | Max.max _ _ a b => rule ``natMax #[fam a, fam b] true
    | Min.min _ _ a b => rule ``natMin #[fam a, fam b] true
    | Nat.floor α _ _ _ x => if α == realType then rule ``floorNatFacts #[fam x] true
    | Nat.ceil α _ _ _ x => if α == realType then rule ``ceilNatFacts #[fam x] true
    | Int.natAbs a => rule ``natAbsInt #[fam a] true
    | Int.toNat a => rule ``natToNat #[fam a] true
    | _ =>
      if let some k := natLit? n then
        if k > 0 && !n.hasLooseBVars then
          rule ``PriceProof.castNumRule #[n, mkRawNatLit (k-1), ← mkEqRefl n]

private def intCast (z : Expr) : Compile Unit := do
  rule ``intFacts #[fam z]
  if let some (a,b) := bin? z ``HAdd.hAdd ``Int then rule ``intAdd #[a,b] true
  else if let some (a,b) := bin? z ``HMul.hMul ``Int then rule ``intMul #[a,b] true
  else if let some (a,b) := bin? z ``HSub.hSub ``Int then rule ``intSub #[a,b] true
  else
    match_expr (meta := false) z with
    | Neg.neg _ _ a => rule ``intNeg #[fam a] true
    | HPow.hPow α β _ _ a n =>
      if α.isConstOf ``Int && β.isConstOf ``Nat then rule ``intPow #[fam a, fam n] true
    | Max.max _ _ a b => rule ``intMax #[fam a, fam b] true
    | Min.min _ _ a b => rule ``intMin #[fam a, fam b] true
    | abs _ _ _ a => rule ``intAbs #[fam a] true
    | Nat.cast _ _ n => rule ``intCastNat #[fam n] true
    | Int.floor α _ _ _ x => if α == realType then rule ``floorFacts #[fam x] true
    | Int.ceil α _ _ _ x => if α == realType then rule ``ceilFacts #[fam x] true
    | _ => pure ()

private def sumOrSub (x a b : Expr) (add static : Bool) : Compile Unit := do
  let y ← term a
  let z ← term b
  if add then rule ``PriceProof.addRule #[y,z]
  unless static do
    rule (if add then ``reverseAdd else ``reverseSub) #[y,z]
    rule (if add then ``PriceProof.triangleAddRule else ``PriceProof.triangleSubRule) #[y,z]
  request (.pair x y)
  request (.pair x z)
  request (.pair y z)

private def quantity (x : Expr) : Compile Unit := do
  modify fun s => {s with terms := s.terms.push x}
  let e := body x
  let static := !e.hasLooseBVars
  if let some n := e.nat? then
    if n == 0 || n == 1 then return
    if static then rule ``PriceProof.numRule #[e, mkRawNatLit (n-1), ← mkEqRefl e]
  if static then rule ``staticFacts #[e]
  if let some (a,b) := realBin? e ``HAdd.hAdd then sumOrSub x a b true static
  else if let some (a,b) := realBin? e ``HSub.hSub then sumOrSub x a b false static
  else if let some (a,b) := realBin? e ``HMul.hMul then
    rule ``mulFacts #[← term a, ← term b]
  else
    match_expr (meta := false) e with
    | Neg.neg _ _ a => rule ``negFacts #[← term a]
    | Inv.inv _ _ a => rule ``invFacts #[← term a]
    | abs _ _ _ a =>
      let y ← term a
      rule ``magFacts #[y]
      rule ``absFacts #[y]
    | Norm.norm α _ a =>
      if α == realType then rule ``PriceProof.normRule #[fam a] true
    | Max.max _ _ a b => rule ``PriceProof.maxRule #[fam a, fam b] true
    | Min.min _ _ a b => rule ``PriceProof.minRule #[fam a, fam b] true
    | Real.sqrt a => rule ``sqrtFacts #[← term a]
    | Real.exp a => rule ``expFacts #[← term a]
    | Real.log a =>
      rule ``zeroLog #[← term a]
      unless static do rule ``logSlow #[x]
    | HPow.hPow α β _ _ a b =>
      if α == realType then
        if β == realType then rule ``rpowFacts #[← term a, ← term b]
        if β.isConstOf ``Int then
          discard <| term (mkApp castInt b)
          rule ``zpowFacts #[← term a, fam b]
        if β.isConstOf ``Nat then
          let y ← term a
          discard <| term (mkApp castNat b)
          rule ``powFacts #[y,fam b]
          if let some k := natLit? b then
            if k % 2 == 0 && !b.hasLooseBVars then
              rule ``PriceProof.evenPowRule #[y, b, mkRawNatLit (k/2), ← mkEqRefl b]
    | Nat.cast _ _ n => natCast n
    | Int.cast _ _ z => intCast z
    | _ => pure ()

/-! ### Cut rules -/

private def anchor (c s x : Expr) (small : Bool) (proof : Expr) : Compile Unit := do
  let a : Anchor := ⟨c, small, #[c, s, mkApp (mkConst ``Large) x, proof]⟩
  modify fun state => {state with anchors := state.anchors.push a}
  request (.large x)
  request (.large s)
  rule (if small then ``smallBasic else ``bigBasic) a.args

private def structured (c x : Expr) (small : Bool) : Compile Unit := do
  let e := body x
  if e.isAppOfArity ``Real.exp 1 then
    let s := fam e.appArg!
    let name := if small then ``littleAnchor else ``bigAnchor
    anchor c s s small (mkApp (mkConst name) s)
    rule ``large_exp #[s]
  else
    let name := if small then ``subpowerAnchor else ``powerAnchor
    anchor c (logOf x) x small (mkApp (mkConst name) x)

private def cut (c : Expr) : Compile Unit := do
  modify fun s => {s with cuts := s.cuts.push c}
  unless c == baseCut do rule ``base_le #[c]
  if c.isAppOfArity ``subpower 1 then
    let x := c.appArg!
    rule ``subpower_le_power #[x]
    structured c x true
  if c.isAppOfArity ``power 1 then
    structured c c.appArg! false

/-! ### Scheduling -/

private def link (x y : Expr) (lemmaName : Name) : Compile Unit := do
  request (.term x)
  request (.term y)
  unless (body x).nat? == some 0 || (body y).nat? == some 0 do
    request (.pair x y)
    rule lemmaName #[x,y]
    round (body x) (body y) ``Nat.cast ``natRound
    round (body x) (body y) ``Int.cast ``intRound
where
  round (a b : Expr) (cast name : Name) : Compile Unit := do
    if a.isAppOfArity cast 3 && b.isAppOfArity cast 3 then
      let m := fam a.appArg!
      let n := fam b.appArg!
      rule name #[m,n]
      rule name #[n,m]

private def schedule : Job → Compile Unit
  | .term x => quantity x
  | .cut c => cut c
  | .scale x => do
    request (.large x)
    request (.cut (smallCut x))
  | .large x => do
    request (.term x)
    rule ``largeLink #[x]
  | .le x y => link x y ``leLink
  | .eq x y => link x y ``eqLink
  | .gap x y => rule ``gapLink #[x,y]
  | .split x y => rule ``splitLink #[x,y]
  | .bridge c x => modify fun s => {s with bridges := s.bridges.push (c,x)}
  | .pair x y =>
    modify fun s => {s with pairs := s.pairs.push (x,y)}

private def next : Compile (Option Job) := modifyGet fun s =>
  if let some (job,q) := s.queue.dequeue? then
    (some job, {s with queue := q})
  else (none,s)

private def flush : Compile Unit := do
  while let some job ← next do
    Core.checkSystem "scale inference schedule"
    schedule job

def generate : Compile Unit := do
  rule ``oneFacts #[]
  rule ``zeroFacts #[]
  request (.term famOne)
  request (.cut baseCut)
  flush
  -- Some targeted additive-multiplicative bridges, already at the cheaper tier
  let anchors := (← get).anchors
  for (c,x) in (← get).bridges do
    if (body x).hasLooseBVars then
      if c == baseCut then rule ``twoBase #[x]
      else if let some a := anchors.find? (·.cut == c) then
        rule (if a.small then ``twoSmall else ``twoBig) (a.args.push x)

def finish : Compile Unit := do
  -- For a disequality atom used only to post equalities,
  -- there's less need to generate the split.
  let mut used := Array.replicate (← get).atoms.size false
  for c in (← get).clauses do
    for l in c.lits do
      unless Engine.pos l do used := used.set! (l / 2) true
  for a in (← get).atoms, yes in used do
    if yes then
      if let .ne x y := a then rule ``neSplit #[x,y]

/-! ### Extra reasoning (at the more expensive tier) -/

private def edgeRules (as : Array Anchor) (cuts : Array Expr) : Compile Unit := do
  for a in as do
    for c in cuts do
      if a.cut == c then continue
      rule (if a.small then ``smallEdge else ``bigEdge) (a.args.push c)
    if a.small then
      for b in as do
        unless b.small do rule ``mixedEdge (a.args ++ b.args)

private def pairRules (x y : Expr) : Compile Unit := do
  unless x == y || (body x).nat? == some 0 || (body y).nat? == some 0 do
    rule ``magLink #[x,y]
    rule ``magLink #[y,x]

/-- Also consider the terms produced by taking logs of power expressions,
for instance `y * log x` for an occurrence of `x ^ y`. -/
private def powers : Compile Unit := do
  for x in (← get).terms do
    match_expr (meta := false) body x with
    | HPow.hPow α β _ _ a b =>
      if α == realType then
        if β == realType then rule ``rpowFacts #[fam a,fam b] true
        if β.isConstOf ``Int then rule ``zpowFacts #[fam a,fam b] true
        if β.isConstOf ``Nat then rule ``powFacts #[fam a,fam b] true
    | Real.sqrt a => rule ``sqrtFacts #[fam a] true
    | _ => pure ()
  flush

private def onLog (x : Expr) : Expr :=
  let e := body x
  if e.isAppOfArity ``Real.exp 1 then fam e.appArg! else logOf x

def enhance (full : Bool) : Compile Unit := do
  powers
  let anchors := (← get).anchors
  edgeRules anchors (← get).cuts
  let terms := (← get).terms
  for x in terms do
    rule ``zeroLog #[x]
    rule ``magFacts #[x]
    rule ``baseBridge #[x]
    if (body x).hasLooseBVars then rule ``logSlowMag #[x]
    for a in anchors do
      rule (if a.small then ``smallBridge else ``bigBridge) (a.args.push x)
  if full then
    for i in [:terms.size] do
      for j in [:i] do pairRules terms[i]! terms[j]!
  else
    -- pairs of interest; also consider their logs if present
    let seen := (← get).seen
    for (x,y) in (← get).pairs do
      pairRules x y
      let s := onLog x
      let t := onLog y
      if seen.contains (.term s) && seen.contains (.term t) then pairRules s t
    for x in terms do pairRules x famOne

end
end OAI.NumberTheory.Transcendence.CurvePeriods.Pair.Ultra.SLP
