module

public import OAI.Tactic.SIMD.Reify.Node
public import OAI.Tactic.SIMD.Reify.OptimizePeephole
public import OAI.Tactic.SIMD.Reify.OptimizePowers
public import OAI.Tactic.SIMD.Reify.OptimizeSlice

/-!
Dispatch of the optimizer's peephole rules.

Runs bottom-up. At each step the node and its children are parameter-normalized
(all scalar arguments raw literals), children already optimized including
normalization/truncation of literal values. Width zero is handled separately.
-/

public meta section

namespace OAI.Tactic.SIMD.Reify.Optimize

open Lean Meta

/-- The lemma chosen at a rewrite step, and arguments after Var Lut. -/
structure Rewrite where
  lemmaName : Name
  args : Array Expr

private def hit (name : Name) (args : Array Expr) : Option Rewrite :=
  some ⟨name, args⟩

private def n := mkRawNatLit
private def w (x : Bits) := n x.w
private def ok := mkApp2 (mkConst ``Eq.refl [1]) (mkConst ``Bool) (mkConst ``Bool.true)

private def lit (x : Bits) : Option Nat :=
  if x.tm.isAppOf ``Tm.lit then getRawNatValue? x.tm.appArg! else none

private def negated (x : Bits) : Option Expr :=
  if x.tm.isAppOf ``Tm.not then some x.tm.appArg! else none

private def triple (x y z : Bits) := #[w x, w y, w z, x.tm, y.tm, z.tm]

private def onApp (x y : Bits) : MetaM (Option Rewrite) := do
  if x.w == 0 then return hit ``appRight #[w y, x.tm, y.tm]
  if y.w == 0 then return hit ``appLeft #[w x, x.tm, y.tm]
  match ← x.node, ← y.node with
  | .extract s _ p, .extract t _ q =>
    return if s == t+y.w && p.tm == q.tm then hit ``fuse #[w p, n t, w x, w y, p.tm] else none
  | .lit i, .lit j => return hit ``Fold.app #[w x, w y, n i, n j]
  | .lit _, .app a b =>
    return if (lit a).isSome then hit ``groupLeft (triple x a b) else none
  | .app a b, .lit _ =>
    return if (lit b).isSome then hit ``groupRight (triple a b y) else none
  | _, _ => return none

private def onExtract (s len : Nat) (x : Bits) : MetaM (Option Rewrite) := do
  -- split at an internal boundary, only for app or a zero-padded part
  let cutAt k := hit ``split #[w x, n s, n (s+len-k), n (k-s), x.tm]
  if s ≥ x.w then return hit ``extractHigh #[w x, n s, n len, x.tm, ok]
  if s == 0 && len == x.w then return hit ``extractId #[w x, x.tm]
  if let some i := lit x then return hit ``Fold.extract #[w x, n s, n len, n i]
  if s+len > x.w then return cutAt x.w
  match ← x.node with
  | .extract t _ y =>
    return hit ``extractExtract #[w y, n t, w x, n s, n len, y.tm, ok]
  | .app a b =>
    let side rule := hit rule #[w a, w b, n s, n len, a.tm, b.tm, ok]
    return if s ≥ b.w then side ``extractLeft
           else if s+len ≤ b.w then side ``extractRight
           else cutAt b.w
  | .mux c a b =>
    return hit ``extractMux #[w x, n s, n len, c.tm, a.tm, b.tm]
  | _ => return none

private def onMux (c x y : Bits) : Option Rewrite :=
  if let some i := lit c then
    hit (if i == 0 then ``muxZero else ``muxOne) #[w x, x.tm, y.tm]
  else if x.tm == y.tm then hit ``muxSelf #[w x, c.tm, x.tm]
  else if let some p := negated c then hit ``muxNot #[w x, p, x.tm, y.tm]
  else if x.w != 1 then none
  else if let some i := lit x then hit (if i == 0 then ``mux0X else ``mux1X) #[c.tm, y.tm]
  else if let some i := lit y then hit (if i == 0 then ``muxX0 else ``muxX1) #[c.tm, x.tm]
  else none

/-- Rules for binary operations. -/
private structure Rules where
  fold : Name
  same : Name := .anonymous
  bit : Name := .anonymous
  rightZero : Name := .anonymous
  rightOnes : Name := .anonymous
  rightPower : Name := .anonymous
  leftZero : Name := .anonymous
  comm : Name := .anonymous

private def binary (x y : Bits) (r : Rules) : Option Rewrite :=
  if x.tm == y.tm && !r.same.isAnonymous then hit r.same #[w x, x.tm]
  else if x.w == 1 && !r.bit.isAnonymous then hit r.bit #[x.tm, y.tm]
  else match lit x, lit y with
    | some i, some j => hit r.fold #[w x, n i, n j]
    | some i, none =>
      if i == 0 && !r.leftZero.isAnonymous then hit r.leftZero #[w y, y.tm]
      else if !r.comm.isAnonymous then hit r.comm #[w x, x.tm, y.tm]
      else none
    | none, some j =>
      if j == 0 && !r.rightZero.isAnonymous then hit r.rightZero #[w x, x.tm]
      else if !r.rightOnes.isAnonymous && j+1 == 1 <<< y.w then hit r.rightOnes #[w x, x.tm]
      else if !r.rightPower.isAnonymous && j == 1 <<< j.log2 then
        hit r.rightPower #[w x, n j.log2, x.tm, ok]
      else none
    | none, none => none

def step? (width : Nat) : Node → MetaM (Option Rewrite)
  | .var .. | .lookup .. => pure none
  | .lit k => pure (if k < 1 <<< width then none else hit ``Fold.lit #[n width, n k])
  | .app x y => onApp x y
  | .extract s l x => onExtract s l x
  | .mux c x y => pure (onMux c x y)
  | .not x => pure <|
    if let some i := lit x then hit ``Fold.not #[w x, n i]
    else if let some p := negated x then hit ``notNot #[w x, p]
    else none
  | .shl x y => pure <|
    if lit x == some 0 then hit ``zeroShl #[w x, w y, y.tm]
    else if let some j := lit y then
      hit (if j < width then ``shlLit else ``shlLarge) #[w x, w y, n j, x.tm, ok, ok]
    else none
  | .lshr x y => pure <|
    if lit x == some 0 then hit ``zeroLshr #[w x, w y, y.tm]
    else if let some j := lit y then hit ``lshrLit #[w x, w y, n j, x.tm, ok]
    else none
  | .and x y => pure <| binary x y {
    fold := ``Fold.and, comm := ``andComm, same := ``andSelf,
    rightZero := ``andZero, rightOnes := ``andOnes }
  | .or x y => pure <| binary x y {
    fold := ``Fold.or, comm := ``orComm, same := ``orSelf,
    rightZero := ``orZero, rightOnes := ``orOnes }
  | .xor x y => pure <| binary x y {
    fold := ``Fold.xor, comm := ``xorComm, same := ``xorSelf,
    rightZero := ``xorZero, rightOnes := ``xorOnes }
  | .eq x y => pure <| binary x y { fold := ``Fold.eq, same := ``eqSelf, bit := ``eqBit }
  | .ult x y => pure <| binary x y {
    fold := ``Fold.ult, same := ``ultSelf, bit := ``ultBit, rightZero := ``ultZero }
  | .add x y => pure <| binary x y {
    fold := ``Fold.add, comm := ``addComm, bit := ``addBit, rightZero := ``addZero }
  | .sub x y => pure <| binary x y {
    fold := ``Fold.sub, same := ``subSelf, bit := ``subBit, rightZero := ``subZero }
  | .mul x y => pure <| binary x y {
    fold := ``Fold.mul, comm := ``mulComm, bit := ``mulBit,
    rightZero := ``mulZero, rightPower := ``mulPow }
  | .udiv x y => pure <| binary x y {
    fold := ``Fold.udiv, leftZero := ``zeroDiv, bit := ``divBit,
    rightZero := ``divZero, rightPower := ``divPow }
  | .umod x y => pure <| binary x y {
    fold := ``Fold.umod, leftZero := ``zeroMod, bit := ``modBit,
    rightZero := ``modZero, rightPower := ``modPow }

end OAI.Tactic.SIMD.Reify.Optimize
