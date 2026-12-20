module

public meta import OAI.NumberTheory.RankCircuits.XTrop.Grid
public meta import OAI.NumberTheory.RankCircuits.XTrop.Augment

/-!
Propagate grid labels, then emit magnitude and gap constraints.
Only a couple of labels desired per expression.
-/

public meta section
set_option autoImplicit true

namespace OAI.NumberTheory.RankCircuits.Tropic.X.Label
open Lean

/-- Core grids, one per track (discrete; base coefficient field at scale two). -/
structure Setup where
  disc : Expr
  field : Expr

def Setup.std (f : FieldCtx) : Setup :=
  ⟨f.fn ``Grid.integral, f.fn ``Grid.rational⟩

/-- Another coefficient field containing the base.
`g` is info to recover its scale. -/
structure Extension (α : Type) where
  grid : Expr
  lift : Expr -- ∀ x, Mem base x → Mem extension x
  g : α

structure Seed (α : Type) where
  discrete : Option Expr := none
  scalar : Option (Option (Extension α) × Expr) := none

def Seed.elevate [Monad m] (s : Seed α) (f : α → m β) : m (Seed β) := do
  return {s with scalar := ← s.scalar.mapM fun (o,p) => do
    return (← o.mapM (fun r => return {r with g := ← f r.g}), p)}

def Seed.empty (s : Seed α) : Bool := s.discrete.isNone && s.scalar.isNone

def Seed.ofInt (c : Setup) (f : FieldCtx) (th : Name) (n : Expr) : Seed α :=
  { discrete := some (mkApp2 (f.fn th) c.disc n)
    scalar := some (none, mkApp2 (f.fn th) c.field n) }

private def Seed.merge (s t : Seed α) : Seed α :=
  let prior := t.scalar.any fun p => p.1.isNone
  ⟨s.discrete <|> t.discrete, if prior then t.scalar else s.scalar <|> t.scalar⟩

inductive OtherOp where
  | inv (x : Var) (h : Expr)
  | pow (x : Var) (n : Nat) (h : Expr)
  | max (x y : Var)
  | min (x y : Var)
  | abs (x : Var)

structure Need where
  pos : Bool := false
  neg : Bool := false
  proof : Option Expr := none -- explicit proof Gap, e.g. from a discrete embedding

def Need.join (x y : Need) : Need :=
  ⟨x.pos || y.pos,x.neg || y.neg,x.proof <|> y.proof⟩

structure Data where
  seeds : Std.HashMap Nat (Seed Var) := {}
  ops : Std.HashMap Nat OtherOp := {}
  need : Std.HashMap Nat Need := {}

def Data.seed (d : Data) (x : Var) (s : Seed Var) : Data :=
  { d with seeds := d.seeds.alter x.idx fun old => some ((old.getD {}).merge s) }

def Data.ask (d : Data) (x : Var) (n : Need) : Data :=
  { d with need := d.need.alter x.idx fun old => some (n.join (old.getD {})) }

def Data.op (d : Data) (x : Var) (o : OtherOp) : Data :=
  { d with ops := d.ops.insert x.idx o }

private structure Track where
  f : FieldCtx
  core : Expr
  field : Bool

private structure Token where
  ext : Option (Extension Var)
  proof : Expr
  /-- Interesting? If the derived grid fact would work without any
  seeds, don't bother emitting. -/
  showIt : Bool

private def Track.fn (t : Track) (ext : Option (Extension Var)) (n : Name) : Expr :=
  mkApp (t.f.fn n) (if let some e := ext then e.grid else t.core)

private def advance (s : Sheet) (data : Data) (t : Track)
    (acc : Array (Option Token)) (v : Var) : Option Token := Id.run do
  let derived := derive s.recipes[v.idx]? data.ops[v.idx]?
  -- For the scalar track, prefer base field.
  if derived.any fun a => a.ext.isNone then return derived
  let some seed := data.seeds[v.idx]? | return derived
  if t.field then
    if let some (ext,h) := seed.scalar then return some ⟨ext,h,true⟩
  else
    if let some h := seed.discrete then return some ⟨none,h,true⟩
  return derived
where
  get (x : Var) := acc[x.idx]!
  binary (x y : Var) (n : Name) (eqn : Option Expr := none) : Option Token := do
    let a ← get x
    let b ← get y
    let ext := a.ext <|> b.ext
    let adapt (a : Token) (x : Var) : Option Expr :=
      if let some e := ext then
        if let some f := a.ext then
          if f.grid == e.grid then some a.proof else none
        else some (mkApp2 e.lift x.e a.proof)
      else some a.proof
    let p ← adapt a x
    let q ← adapt b y
    let fn := mkApp2 (t.fn ext n) x.e y.e
    let h := if let some h := eqn then mkApp4 fn v.e p q h else mkApp2 fn p q
    return ⟨ext,h,a.showIt || b.showIt⟩

  derive : Option Dag.Recipe → Option OtherOp → Option Token
    | some (.add x y h), _ => binary x y ``G.add (some h)
    | some (.sub x y h), _ => binary x y ``G.sub (some h)
    | some (.mul x y h), _ => binary x y ``G.mul (some h)
    | some (.scale x n m h), _ => do
      let a ← get x
      if n == 1 then
        return {a with proof := mkApp5 (t.fn a.ext ``G.multiple) x.e v.e (mkRawNatLit m) a.proof h}
      if t.field then
        let proof := mkAppN (t.fn a.ext ``G.scale)
          #[x.e,v.e,mkRawNatLit (n-1),mkRawNatLit m,a.proof,h,Cash.rflTrue]
        return {a with proof}
      none
    | _, some (.max x y) => binary x y ``G.hi
    | _, some (.min x y) => binary x y ``G.lo
    | _, some (.abs x) => do
      let a ← get x
      return { a with proof := mkApp2 (t.fn a.ext ``G.abs') x.e a.proof }
    | _, some (.inv x h) => do
      guard t.field
      let a ← get x
      return { a with proof := mkApp5 (t.fn a.ext ``G.invert) x.e v.e a.proof h Cash.rflTrue }
    | _, some (.pow x n h) => do
      let a ← get x
      return { a with proof := mkApp5 (t.fn a.ext ``G.pow) x.e v.e (mkRawNatLit n) a.proof h }
    | _, _ => none

private def tokens (t : Track) (s : Sheet) (d : Data) : Array (Option Token) :=
  if d.seeds.isEmpty then Array.replicate s.p.vars.size none else
  let unit n : Option Token := some ⟨none,t.fn none n,false⟩
  s.p.vars.foldl (fun a v =>
    if v.idx < 2 then a else a.push (advance s d t a v))
    #[unit ``G.zero,unit ``G.one]

private def finishOps (d : Data) (s : Sheet) : Data :=
  s.p.mag.foldl (fun d row => match row with
    | .eq (.inv x y h) => d.op y (.inv x h)
    | .eq (.pow x y n h) => d.op y (.pow x n h)
    | _ => d) d

private def scalar (t : Track) (x : Var) (a : Token) : Input.M Unit := do
  let p ← get
  let g ← if let some e := a.ext then Input.scaleFor e.g else pure p.unitScale
  let arg n := mkApp3 (t.fn a.ext n) x.e a.proof Cash.rflTrue
  Input.unit (← Input.cmp g x p.one) (arg ``G.upper)
  Input.fact #[x.nz] (← Input.cmp g p.one x) (arg ``G.lower)

private def rflFalse :=
  mkApp2 (mkConst ``Eq.refl [Level.one]) (mkConst ``Bool) (mkConst ``Bool.false)

private def stepGap (f : FieldCtx) (x : Var) (pr : Expr)
    (lower pos neg : Bool) : Dag.M Unit := do
  let one ← Dag.one
  let app n := mkApp2 (f.fn n) x.e pr

  if lower then
    Dag.input do
      let l ← Input.cmp (← get).unitScale one x
      Input.fact #[x.nz] l (app ``Gap.lower)
  if pos || neg then
    Dag.input (modify fun p => {p with signSplits := p.signSplits.push (x.nz,x)})
  if pos then
    let slack ← Dag.diff x one
    Dag.input (Input.fact #[x.np.flip] slack.nn (app ``Gap.pos))
  if neg then
    let slack ← Dag.add (mkApp2 (f.fn ``Op.add) x.e one.e) x one
    Dag.input (Input.fact #[x.nn.flip] slack.np (app ``Gap.neg))

/-- Merge recipe additions (rewrite aliases). -/
private def sheet (s : Dag.State) (extra : Std.HashMap Nat Dag.Recipe) : Sheet :=
  ⟨s.p, extra.fold (fun rs k v => rs.insert k v) s.recipes⟩

private def emit (s : Sheet) (setup : Setup) (d : Data) (all : Bool)
    (preview : Cdcl.State) : Dag.M Unit := do
  let f := s.p.f
  let d := finishOps d s
  let t := { f, core := setup.field, field := true : Track }
  let lattice := { f, core := setup.disc, field := false : Track }
  let arch := tokens t s d
  let ints := tokens lattice s d
  for x in s.p.vars do
    if preview.holds x.zero || !engaged s.p x then continue
    let mut lower := true
    if let some a := arch[x.idx]!.filter (·.showIt) then
      Dag.input (scalar t x a)
      lower := a.ext.isSome

    let n := d.need[x.idx]?.getD {}
    let pr := n.proof <|> do
      let a ← ints[x.idx]!
      guard a.showIt
      return mkApp3 (lattice.fn none ``G.gap) x.e a.proof rflFalse
    if let some pr := pr then
      stepGap f x pr lower
        ((n.pos || all) && !preview.holds x.np)
        ((n.neg || all) && !preview.holds x.nn)

/-- Prepare final sheet. -/
def finish (s : Dag.State) (setup : Setup) (d : Data) (all : Bool)
    (extra : Std.HashMap Nat Dag.Recipe) : CoreM Sheet := do
  let sh := sheet s extra
  if d.seeds.isEmpty && !d.need.any (fun _ n => n.proof.isSome) then return sh
  let (done,preview) ← (Input.finalize s.p).sat.saturate
  if done.isSome then return sh
  let (_,s) := (emit sh setup d all preview).run s
  return sheet s extra

end OAI.NumberTheory.RankCircuits.Tropic.X.Label
