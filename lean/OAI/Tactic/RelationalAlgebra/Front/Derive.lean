module

public meta import OAI.Tactic.ProofInput
public import OAI.Tactic.RelationalAlgebra.Front.Instantiate
public import OAI.Tactic.RelationalAlgebra.Front.Induct

public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Deriving a final fact by a log of Horn inferences

`ra_forward Thm using X Pkg "path"`, all names fully qualified. X is a concrete `ra_instance` for a schema with `forward` rules. Pkg is
the RelationalAlgebra export used.

The command generates a theorem (public) and reserves its namespace
for auxiliaries. It proves a goal predicate on a key of width zero,
in the concrete instance's environment.

## The proof

There is a list per predicate of *facts*: keys the certificate intends
to prove. There is a rank attached to each fact, just for the proof;
not the measure sometimes used elsewhere for semantic recursion.
We prove all facts by induction on rank. Each corresponds to an
application of a forward rule, where atom premises are cited from facts
of lower rank. We organize this proof in blocks (many instances of the
same rule), with the help of RelationalAlgebra proofs of the requisite index, key,
rank, and scalar premise assertions.

See `Induct.lean` for the logical lemmas. Here we generate proof
terms from them, referring to the appropriate rules and RelationalAlgebra theorems,
and conclude.
-/

namespace Derive

meta section

open Lean Meta

private inductive Reason where
  | scalar (proof : Nat)
  | cite (pred : Nat) (ptr wanted : Nat) (bound eq lt : Nat)
deriving Inhabited

private structure Block where
  n : Nat
  rule : Name
  -- scalar DAG IDs in local row variable
  args : Nat
  concl : Nat
  -- proof matching conclusion to recorded key
  eq : Nat
  premises : Array Reason
deriving Inhabited

private structure Family where
  n : Nat
  rankW : Nat
  keyW : Nat
  p : Expr
  key : Expr
  rank : Expr
  blocks : Array Block
deriving Inhabited

private structure Gen where
  name : Name
  concrete : Name
  pkg : Export
  env : Array Expr
  families : Array Family
  goal : Nat

-- All families/blocks used have positive size.
private def bits (n : Nat) := n.log2 + 1

private abbrev Parser := StateT (List String) MetaM

private def token : Parser String := do
  let t::ts ← get | throwError "unexpected EOF"
  set ts; return t

private def nat : Parser Nat := do
  let some x := (← token).toNat? | throwError "expected number"
  return x

private def ident : Parser Name := do
  return ((← token).splitOn ".").foldl Name.str Name.anonymous

private def array {α} (p : Parser α) : Parser (Array α) := do
  let mut xs := #[]
  for _ in [:← nat] do xs := xs.push (← p)
  return xs

private def readLog (name concrete : Name) (pkg : Export) (env : Array Expr) :
    Parser Gen := do
  let goal ← nat
  let rankW ← nat
  let families ← array do
    let pred ← ident
    let keyW ← nat
    let n ← nat
    let p := mkAppN (mkConst (concrete ++ `pred ++ pred)) env
    let fn (id : Nat) : Expr :=
      mkLambda `i .default (mkBV (bits n)) (pkg.expr (fun _ _ => mkBVar 0) id)
    let key := fn (← nat)
    let rank := fn (← nat)
    let blocks ← array do
      let m ← nat
      let r ← ident
      let args ← nat
      let concl ← nat
      let eq ← nat
      let premises ← array do
        match ← token with
        | "scalar" => return Reason.scalar (← nat)
        | "cite" => return Reason.cite (← nat) (← nat) (← nat) (← nat) (← nat) (← nat)
        | _ => throwError "bad premise"
      return (⟨m,r,args,concl,eq,premises⟩ : Block)
    return ({ n, rankW, keyW, p, key, rank, blocks } : Family)
  return { name, concrete, pkg, env, families, goal }

private def Family.w (f : Family) := bits f.n

private abbrev num := mkRawNatLit

private def Family.lemma (f : Family) (nm : Name) (args : Array Expr) :=
  mkAppN (mkConst nm)
    (#[num f.rankW, num f.w, num f.keyW, f.p, f.key, f.rank] ++ args)

private def Family.part (f : Family) (k : Expr) (lo hi : Nat) :=
  f.lemma ``Part #[k, num lo, num hi]

private def Family.root (f : Family) (k : Expr) :=
  f.part k 0 f.n

private def natural := mkConst ``Nat

private def suc (k : Expr) := mkApp (mkConst ``Nat.succ) k

private partial def balanced {α} [Inhabited α] (join : α → α → α) (xs : Array α) : α :=
  if xs.size ≤ 1 then xs[0]!
  else
    let mid := xs.size / 2
    join (balanced join (xs.take mid)) (balanced join (xs.drop mid))

private def Gen.addDecl (g : Gen) (name : Name) (thm : Bool)
    (locals : Array Expr) (type value : Expr) : MetaM Expr := do
  let binders := g.env ++ locals
  declare name thm (← mkForallFVars binders type) (← mkLambdaFVars binders value)
  return mkAppN (mkConst name) binders

/-- Defining the induction predicate factors out the statement used
across blocks. -/
private def Gen.stage (g : Gen) : MetaM Expr := do
  let value ← withLocalDeclD `k natural fun k =>
    mkLambdaFVars #[k] (balanced mkAnd (g.families.map (·.root k)))
  g.addDecl (g.name ++ `stage) false #[] (← mkArrow natural (mkSort 0)) value

private partial def Gen.get (g : Gen) (i : Nat) (pf : Expr) : Expr :=
  go i g.families.size pf
where
 go (j n : Nat) (pf : Expr) : Expr :=
  if n ≤ 1 then pf
  else
    let mid := n / 2
    if j < mid then go j mid (mkProj ``And 0 pf)
    else go (j-mid) (n-mid) (mkProj ``And 1 pf)

private def Gen.andProof (g : Gen) (k : Expr) (pfs : Array Expr) : Expr :=
  (balanced (fun (a,p) (b,q) =>
    (mkAnd a b, mkApp4 (mkConst ``And.intro) a b p q))
    ((g.families.map (·.root k)).zip pfs)).2

private def boundTy (n : Nat) (i : Expr) :=
  mkHolds (mkApp3 (mkConst ``Op.ult) (num (bits n)) i (mkLit (bits n) n))

private def shift (w off v : Nat) (i : Expr) :=
  mkApp3 (mkConst ``Op.add) (num w)
    (mkApp4 (mkConst ``Op.extract) (num v) (num 0) (num w) i)
    (mkLit w off)

private def Gen.blockProof (g : Gen) (k ih : Expr)
    (f : Family) (off : Nat) (b : Block) : MetaM Expr := do
  let v := bits b.n
  let proof ← withLocalDeclD `i (mkBV v) fun i =>
    withLocalDeclD `hi (boundTy b.n i) fun hi => do
      let j := shift f.w off v i
      let key := mkApp f.key j
      let rank := mkApp f.rank j
      let earlier := mkApp3 (mkConst ``Earlier) (num f.rankW) rank (suc k)
      withLocalDeclD `hr earlier fun hr => do
        -- All RelationalAlgebra theorems here unary: one local index and its bound.
        let p id := mkApp2 (mkConst (g.pkg.theoremRef id).name) i hi
        let t := g.pkg.exprM (fun _ _ => i)
        let pf := StateT.run' (m := Id) (s := {}) do
          let mut pf := mkAppN
            (mkConst (g.concrete ++ `forward ++ b.rule))
            (g.env.push (← t b.args))
          for premise in b.premises do
            match premise with
            | .scalar id => pf := mkApp pf (p id)
            | .cite idx ptr wanted bound eq lt =>
              let q := g.families[idx]!
              let pr := q.lemma ``cite
                #[k, num q.n, g.get idx ih, ← t ptr, ← t wanted, rank,
                  p bound, p eq, p lt, hr]
              pf := mkApp pf pr
          return mkApp6 (mkConst ``record) (num f.keyW) f.p key
            (← t b.concl) (p b.eq) pf
        mkLambdaFVars #[i,hi,hr] pf
  let ok ← mkEqRefl (mkConst ``Bool.true)
  return f.lemma ``block #[suc k, num off, num v, num b.n, ok, proof]

private def Gen.recur (g : Gen) (stage : Expr) : MetaM Expr := do
  let zero := g.andProof (mkConst ``Nat.zero)
    (g.families.map fun f => f.lemma ``base #[num f.n])
  let succ ← withLocalDeclD `k natural fun k =>
    withLocalDeclD `ih (mkApp stage k) fun ih => do
      let mut roots := #[]
      for f in g.families, idx in [:g.families.size] do
        let mut off := 0
        let mut blocks := #[]
        for b in f.blocks do
          let pf ← g.blockProof k ih f off b
          let stop := off + b.n
          let pf ← g.addDecl (g.name.str s!"block{idx}_{off}") true
            #[k,ih] (f.part (suc k) off stop) pf
          blocks := blocks.push (off,stop,pf)
          off := stop
        let (_,_,pf) := balanced (fun (lo,mid,x) (_,hi,y) =>
          (lo,hi, f.lemma ``union #[suc k, num lo, num mid, num hi, x,y])) blocks
        roots := roots.push pf
      mkLambdaFVars #[k,ih] (g.andProof (suc k) roots)
  return mkApp3 (mkConst ``induction) stage zero succ

private def Gen.emit (g : Gen) : MetaM Unit := do
  let stage ← g.stage
  let recPf ← g.recur stage
  let last ← withLocalDeclD `k natural fun k =>
    mkLambdaFVars #[k] (g.get g.goal (mkApp recPf k))
  let f := g.families[g.goal]!
  let pf := mkApp5 (mkConst ``done) (num f.rankW) f.p f.key f.rank last
  let _ ← g.addDecl g.name true #[] (mkApp f.p (mkLit 0 0)) pf

/-- Replay a log proof. -/
elab "ra_forward " name:ident " using " concrete:ident pkg:ident path:str : command =>
  Elab.Command.liftTermElabM <| withExporting do
    let pkg ← getExport pkg.getId
    let file ← readTextInput path.getString
    let tokens := ((file.replace "\n" " ").splitOn " ").filter (!·.isEmpty)
    let ns := concrete.getId
    forallTelescope (← getConstInfo (ns ++ `scope)).type fun env _ => do
      let g ← (readLog name.getId ns pkg env).run' tokens
      g.emit
