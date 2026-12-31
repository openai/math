module
public meta import Lean.Meta.WHNF
public import OAI.Tactic.SIMD.Reify.Interface
public import OAI.Tactic.SIMD.Reify.Rules

/-!
Compile scalar expressions into `Tm`. Produces terms and proofs with DAG sharing;
no name-based caches outside an individual call to `mkReifier`.
-/

public meta section
namespace OAI.Tactic.SIMD.Reify

open Lean Meta

private def dataKind (ty : Expr) : MetaM Kind := do
  return .data ty (← synthCodec ty).1

private def boolKind : MetaM Kind := dataKind (mkConst ``Bool)
private def bvTy (w : Nat) : Expr := mkApp (mkConst ``BitVec) (mkRawNatLit w)

/-- Instantiate a rule, read back the term from the conclusion.
If kind omitted, result is a bit-vector. -/
private def rule (s : Semantics) (kind? : Option Kind) (lemmaName : Name)
    (args : Array Expr := #[]) : MetaM Result := do
  let proof := mkAppN (mkConst lemmaName) (s.args ++ args)
  let conclusion ← inferType proof
  let eqn ← match kind? with
    | some .prop =>
      let_expr Iff lhs _ := conclusion | throwError "bad prop rule {lemmaName}"
      pure lhs
    | _ => pure conclusion
  let_expr Eq _ lhs _ := eqn | throwError "bad eq rule {lemmaName}"
  let val ← match kind? with
    | some .nat =>
      let_expr BitVec.toNat _ v := lhs | throwError "bad nat rule {lemmaName}"
      pure v
    | _ => pure lhs
  let_expr Tm.eval _ _ _ _ width tm := val | throwError "bad eval rule {lemmaName}"
  let w ← readNat width
  let kind ← match kind? with
    | some k => pure k
    | none => dataKind (bvTy w)
  return { w, tm, kind, proof }

private def widthArg (r : Result) := mkRawNatLit r.w

private def rflTrue : MetaM Expr := mkEqRefl (mkConst ``Bool.true)

private def reifyLiter (s : Semantics) (w k : Nat) (kind? : Option Kind := none) :=
  rule s kind? ``Rule.literal #[mkRawNatLit w, mkRawNatLit k]

private def reifyNat (s : Semantics) (k : Nat) : MetaM Result := do
  let w := if k == 0 then 0 else k.log2 + 1
  rule s (some .nat) ``Rule.natLiteral #[mkRawNatLit w, mkRawNatLit k, ← rflTrue]

private def widenNat (s : Semantics) (n : Expr) (r : Result) (w : Nat) : MetaM Result := do
  if r.w == w then return r
  rule s (some .nat) ``Rule.natWiden
    #[widthArg r, mkRawNatLit w, r.tm, n, r.proof, ← rflTrue]

/-! ## Codec layout for record introduction/elimination

Assume that encoding a constructor is defeq to appending the fields' encodings
(balanced, low-field first), as for deriving `Codec`. As usual this assumption
is not trusted: it concerns whether generated terms type check.
-/

private def encode (ty c x : Expr) : Expr :=
  mkApp3 (mkConst ``Codec.encode) ty c x

private partial def packFields (s : Semantics) (recall : Reifier)
    (fields : Array Expr) (start size : Nat) : MetaM (Expr × Result) := do
  if size == 0 then
    let r ← reifyLiter s 0 0
    let v := mkApp2 (mkConst ``BitVec.ofNat) (mkRawNatLit 0) (mkRawNatLit 0)
    return (v, r)
  else if size == 1 then
    let e := fields[start]!
    let r ← recall e
    let .data ty c := r.kind | throwError "field has no codec"
    return (encode ty c e, r)
  else
    let m := size / 2
    let (l,x) ← packFields s recall fields start m
    let (h,y) ← packFields s recall fields (start+m) (size-m)
    let v := mkApp4 (mkConst ``BitVec.append) (widthArg y) (widthArg x) h l
    let r ← rule s none ``Rule.append
      #[widthArg y, widthArg x, y.tm, x.tm, h, l, y.proof, x.proof]
    return (v, r)

/-- Encoded bits of all fields in the range. -/
private partial def fieldBits (ind : Name) (major : Expr)
    (start size : Nat) : MetaM (Nat × Expr) := do
  if size ≤ 1 then
    let e := mkProj ind start major
    let ty ← inferType e
    let (c,w) ← synthCodec ty
    return (w, encode ty c e)
  else
    let m := size / 2
    let (k,l) ← fieldBits ind major start m
    let (w,h) ← fieldBits ind major (start+m) (size-m)
    return (w+k, mkApp4 (mkConst ``BitVec.append) (mkRawNatLit w) (mkRawNatLit k) h l)

private partial def projectField (s : Semantics) (ind : Name) (major : Expr) (target : Nat)
    (start size : Nat) (r : Result) : MetaM Result := do
  if size ≤ 1 then
    return { r with kind := ← dataKind (← inferType (mkProj ind target major)) }
  else
    let m := size / 2
    let (k,l) ← fieldBits ind major start m
    let (w,h) ← fieldBits ind major (start+m) (size-m)
    let args := #[mkRawNatLit w, mkRawNatLit k, r.tm, h, l, r.proof]
    if target < start+m then
      projectField s ind major target start m (← rule s none ``Rule.projLow args)
    else
      projectField s ind major target (start+m) (size-m) (← rule s none ``Rule.projHigh args)

/-! ## Fallback: head reduction and records -/

private def fallback (s : Semantics) (recall : Reifier) (e : Expr) : MetaM Result := do
  if let .proj ind i major := e.getAppFn then
    let args := e.getAppArgs
    -- Projecting packed records; try syntactic constructor first.
    if let some v ← projectCore? major i then return ← recall (mkAppN v args)
    if args.isEmpty && ind != ``BitVec then
      if let some _ ← synthInstance? (mkApp (mkConst ``Codec) (← inferType major)) then
        let info ← getConstInfoInduct ind
        let [ctor] := info.ctors | throwError "expected record"
        let cv ← getConstInfoCtor ctor
        return ← projectField s ind major i 0 cv.numFields (← recall major)
    -- Otherwise, e.g. projecting functions from instances, use reduction.
    if let some v ← project? major i then return ← recall (mkAppN v args)
  else if let some name := e.getAppFn.constName? then
    if let .ctorInfo cv ← getConstInfo name then
      unless cv.induct != ``BitVec && e.getAppNumArgs == cv.numParams + cv.numFields do
        throwError "unsupported constructor {name}"
      let kind ← dataKind (← inferType e)
      let (_,r) ← packFields s recall e.getAppArgs cv.numParams cv.numFields
      return { r with kind }

  -- Reduce while staying away from projections not yet inspected.
  let v ← withConfig (fun c => { c with proj := .no }) <| whnfCore e
  if v != e then return ← recall v
  if let some v ← unfoldDefinition? e then return ← recall v
  throwError "unsupported by SIMD reifier: {e}"

/-! ## Dispatch -/

private def natBoth (s : Semantics) (kind : Kind) (name : Name)
    (a b : Expr) (x y : Result) : MetaM Result := do
  let w := max x.w y.w
  let x ← widenNat s a x w
  let y ← widenNat s b y w
  rule s (some kind) name #[widthArg x, x.tm, y.tm, a, b, x.proof, y.proof]

private def doEq (s : Semantics) (recall : Reifier) (a b : Expr) : MetaM Result := do
  let x ← recall a
  let y ← recall b
  match x.kind with
  | .nat => natBoth s .prop ``Rule.natEq a b x y
  | .prop =>
    rule s (some .prop) ``Rule.peq #[x.tm, y.tm, a, b, x.proof, y.proof]
  | .data ty code =>
    rule s (some .prop) ``Rule.dataEq #[ty, code, x.tm, y.tm, a, b, x.proof, y.proof]

private def doBEq (s : Semantics) (recall : Reifier) (ty be a b : Expr) : MetaM Result := do
  let r ← doEq s recall a b
  let lawful ← synthInstance (mkApp2 (mkConst ``LawfulBEq [.zero]) ty be)
  rule s (some (← boolKind)) ``Rule.toBEq #[ty, be, lawful, r.tm, a, b, r.proof]

private def doBranch (s : Semantics) (recall : Reifier)
    (p a b : Expr) (dec? : Option Expr) : MetaM Result := do
  let c ← recall p
  let x ← recall a
  let y ← recall b
  let applyRule := fun (params : Array Expr) (iteRule condRule : Name) (x y : Result) =>
    let args := params ++ #[c.tm, x.tm, y.tm, p, a, b, c.proof, x.proof, y.proof]
    match dec? with
    | some d => rule s (some x.kind) iteRule (args.push d)
    | none => rule s (some x.kind) condRule args
  match x.kind with
  | .nat =>
    let w := max x.w y.w
    applyRule #[mkRawNatLit w] ``Rule.natIte ``Rule.natCond
      (← widenNat s a x w) (← widenNat s b y w)
  | .prop => applyRule #[] ``Rule.pite ``Rule.pcond x y
  | .data ty code => applyRule #[ty,code] ``Rule.dataIte ``Rule.dataCond x y

private def step (ctx : Context) (recall : Reifier) (e : Expr) : MetaM Result := do
  let s := ctx.toSemantics
  let unary := fun k name a (params : Result → Array Expr) extra => do
    let x ← recall a
    rule s k name (params x ++ #[x.tm,a,x.proof] ++ extra)
  let bin := fun k name a b (params : Result → Result → Array Expr) extra => do
    let x ← recall a
    let y ← recall b
    rule s k name (params x y ++ #[x.tm,y.tm,a,b,x.proof,y.proof] ++ extra)
  let w := fun x => #[widthArg x]
  let w1 := fun x (_ : Result) => w x
  let ww := fun x y => #[widthArg x, widthArg y]
  let binaryBV := fun n a b => bin none n a b w1 #[]
  let binaryP := fun n a b => bin (some .prop) n a b (fun _ _ => #[]) #[]
  let binaryB := fun n a b => do bin (some (← boolKind)) n a b (fun _ _ => #[]) #[]
  let nat := fun k n a b => do natBoth s k n a b (← recall a) (← recall b)

  match e with
  | .lit (.natVal k) => return ← reifyNat s k
  | .forallE _ p q _ =>
    if q.hasLooseBVars || !(← isProp p) then throwError "unsupported forall: {e}"
    return ← binaryP ``Rule.pimp p q
  | _ => pure ()

  match_expr e with
  | True => rule s (some .prop) ``Rule.truth
  | False => rule s (some .prop) ``Rule.falsity
  | Not a => unary (some .prop) ``Rule.pnot a (fun _ => #[]) #[]
  | And a b => binaryP ``Rule.pand a b
  | Or a b => binaryP ``Rule.por a b
  | Iff a b => binaryP ``Rule.piff a b
  | Eq _ a b => doEq s recall a b
  | ite _ p d a b => doBranch s recall p a b (some d)
  | cond _ p a b => doBranch s recall p a b none
  | Bool.false => reifyLiter s 1 0 (some (← boolKind))
  | Bool.true => reifyLiter s 1 1 (some (← boolKind))
  | Bool.not a => unary (some (← boolKind)) ``Rule.boolNot a (fun _ => #[]) #[]
  | Bool.and a b => binaryB ``Rule.boolAnd a b
  | Bool.or a b => binaryB ``Rule.boolOr a b
  | Bool.xor a b => binaryB ``Rule.boolXor a b
  | BEq.beq ty be a b => doBEq s recall ty be a b
  | Decidable.decide a d => unary (some (← boolKind)) ``Rule.decideBool a (fun _ => #[]) #[d]

  | Table.row ty t a =>
    let x ← recall a
    let label ← ctx.mkLookup t x.toBits
    let (c,k) ← synthCodec ty
    rule s (some (.data ty c)) ``Rule.lookup
      #[mkRawNatLit k, widthArg x, label, x.tm, a, x.proof]
  | Table.size _ _ => reifyNat s (← readNat e)
  | Codec.width _ _ => reifyNat s (← readNat e)
  | Codec.encode _ _ a =>
    let x ← recall a
    return { x with kind := ← dataKind (bvTy x.w) }
  | Codec.decode ty code a =>
    unary (some (.data ty code)) ``Rule.decode a (fun _ => #[ty,code]) #[]

  | Nat.zero => reifyNat s 0
  | Nat.succ a => nat .nat ``Rule.natAdd a (mkRawNatLit 1)
  | Nat.add a b => nat .nat ``Rule.natAdd a b
  | Nat.sub a b => nat .nat ``Rule.natSub a b
  | Nat.mul a b => bin (some .nat) ``Rule.natMul a b ww #[]
  | Nat.div a b => nat .nat ``Rule.natDiv a b
  | Nat.mod a b => nat .nat ``Rule.natMod a b
  | Nat.land a b => nat .nat ``Rule.natAnd a b
  | Nat.lor a b => nat .nat ``Rule.natOr a b
  | Nat.xor a b => nat .nat ``Rule.natXor a b
  | Nat.lt a b => nat .prop ``Rule.natLt a b
  | Nat.le a b => nat .prop ``Rule.natLe a b
  | Nat.shiftRight a b => bin (some .nat) ``Rule.natShr a b ww #[]
  | Nat.testBit a b => bin (some (← boolKind)) ``Rule.natTest a b ww #[]
  | Nat.shiftLeft a b =>
    let k ← readNat b
    unary (some .nat) ``Rule.natShl a (fun x => #[widthArg x, mkRawNatLit k]) #[]
  | Nat.pow _ _ => reifyNat s (← readNat e)

  | BitVec.not _ a => unary none ``Rule.bnot a w #[]
  | BitVec.neg _ a => unary none ``Rule.neg a w #[]
  | BitVec.and _ a b => binaryBV ``Rule.band a b
  | BitVec.or _ a b => binaryBV ``Rule.bor a b
  | BitVec.xor _ a b => binaryBV ``Rule.bxor a b
  | BitVec.add _ a b => binaryBV ``Rule.badd a b
  | BitVec.sub _ a b => binaryBV ``Rule.bsub a b
  | BitVec.mul _ a b => binaryBV ``Rule.bmul a b
  | BitVec.udiv _ a b => binaryBV ``Rule.budiv a b
  | BitVec.umod _ a b => binaryBV ``Rule.bumod a b
  | BitVec.ult _ a b => bin (some (← boolKind)) ``Rule.bult a b w1 #[]
  | BitVec.toNat _ a => unary (some .nat) ``Rule.toNat a w #[]
  | BitVec.ofBool a =>
    return { (← recall a) with kind := ← dataKind (bvTy 1) }
  | BitVec.ofNat k a =>
    let k ← readNat k
    if let some n ← getNatValue? a then
      reifyLiter s k n
    else
      unary none ``Rule.ofNat a (fun x => #[widthArg x,mkRawNatLit k]) #[]
  | BitVec.ofNatLT k a h =>
    let k ← readNat k
    unary none ``Rule.ofNatLT a (fun x => #[widthArg x,mkRawNatLit k]) #[h]
  | BitVec.append _ _ a b => bin none ``Rule.append a b ww #[]
  | BitVec.shiftLeft _ a b => bin none ``Rule.shl a b ww #[]
  | BitVec.ushiftRight _ a b => bin none ``Rule.lshr a b ww #[]
  | BitVec.getLsbD _ a b => bin (some (← boolKind)) ``Rule.getBit a b ww #[]
  | BitVec.setWidth _ k a =>
    let k ← readNat k
    unary none ``Rule.resize a (fun x => #[widthArg x,mkRawNatLit k]) #[]
  | BitVec.extractLsb' _ start len a =>
    let l ← readNat len
    if let some k ← getNatValue? start then
      unary none ``Rule.extract a (fun x => #[widthArg x,mkRawNatLit k,mkRawNatLit l]) #[]
    else
      bin none ``Rule.dynExtract a start (fun x y => ww x y ++ #[mkRawNatLit l]) #[]

  | LT.lt ty _ a b =>
    if (← whnf ty).isAppOf ``BitVec then bin (some .prop) ``Rule.blt a b w1 #[]
    else fallback s recall e
  | LE.le ty _ a b =>
    if (← whnf ty).isAppOf ``BitVec then bin (some .prop) ``Rule.ble a b w1 #[]
    else fallback s recall e
  | GetElem.getElem ty idx _ _ _ a b h =>
    if (← whnf ty).isAppOf ``BitVec && (← whnf idx).isConstOf ``Nat then
      bin (some (← boolKind)) ``Rule.getElemBit a b ww #[h]
    else fallback s recall e

  | _ => fallback s recall e

private partial def run (ctx : Context) (cache : IO.Ref (Std.HashMap Expr Result))
    (e : Expr) : MetaM Result := withIncRecDepth do
  if let some r := (← cache.get)[e]? then return r
  let recall := run ctx cache
  let r ← match ← ctx.custom? recall e with
    | some r => pure r
    | none => step ctx recall e
  cache.modify (·.insert e r)
  return r

def mkReifier (ctx : Context) : MetaM Reifier := do
  let cache ← IO.mkRef {}
  return fun e => withTransparency .all <|
    withOptions (smartUnfolding.set · false) <| run ctx cache e

end OAI.Tactic.SIMD.Reify
