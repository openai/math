module
public import OAI.Tactic.SIMD.Backend.Dispatch
public import OAI.Tactic.SIMD.Backend.Rank
public meta import OAI.Tactic.SIMD.Backend.Rank

/-!
# Building columns: lookups and ranks

Typically `rowsBlock`: we have requested a bundle via dispatch (job
ID, not value), but simulate results directly from the semantics;
packed values cached for rematerialization. Predictions only; as
always, the kernel checks the generated proofs.
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

private def unpacked (t : Series) :=
  t.parts.map fun b => unpack b.len t.w b.val

private def exactCost (w k m n : Nat) : Reify.Cost :=
  ⟨(7*w+3*k+9*tagBits m)*n, 90⟩

private def generalCost (w k m n : Nat) : Reify.Cost :=
  let l := max k (tagBits m)
  exactCost w k m n + ⟨(80*l+10*w+5)*n,
    220 + 60*Vertical.depth (l+w) + 40*tagBits m⟩

private def second (xs : Array Nat) := xs[1]!

private inductive Request where
  | span (start : Nat)
  | exact
  | general
deriving Inhabited

private def requests (m : Nat) (q : Array (Thunk (Array Nat))) : Array Request × Array (Array Nat) :=
  (q.map fun lanes =>
    let idx := lanes.get
    match Engine.span? m idx with
    | some a => (.span a, #[])
    | none => (if Engine.exactKeys m idx then .exact else .general, idx)).unzip

def lookup (d : Desc) (src q : Series) : M Series := do
  let w := d.w
  let k := q.w
  let m := src.n
  let (rs,req) := requests m (← q.lanes)
  let payload := Engine.lookup m (← read).rows (← src.lanes)
  let msgs ← dispatch src req
  let prep nm := call nm #[w,k,m] #[src.sem,q.sem]
  let parts ← chunks d.n fun i s => do
    let x := q.parts[i]!.toRef
    let deps := #[x.id, msgs[i]!]
    match rs[i]! with
    | .span a =>
      let y ← readBlock src ⟨a,s.len⟩
      let step := mkApp (atSpan (prep ``lookupSpan) s) (mkRawNatLit a)
      block d s step #[x,y.toRef] second (indexCost s.len (tagBits m) + ⟨2*k*s.len,20⟩) 2
    | .exact =>
      rowsBlock d s (mkApp (prep ``lookupExact) (span s)) deps
        (payload req[i]!) (exactCost w k m s.len) 1
    | .general =>
      rowsBlock d s (mkApp (prep ``lookupGeneral) (span s)) deps
        (payload req[i]!) (generalCost w k m s.len) 1
  return ⟨d,parts⟩

structure Dictionary where
  sorted : Ref
  /-- If needed -/
  pairs : Series
  keys : Thunk (Array Nat)
deriving Inhabited

def dictionary (src : Series) (needPairs : Bool) (knownSorted : Option Expr) : M Dictionary := do
  let m := src.n
  let w := src.w
  let n := m+1
  let prep nm := call nm #[w,m] #[src.sem]

  -- Padding and shifts
  let zero ← point ⟨1,w,call ``Col.lit #[w,0]⟩ (.lit 0) #[]
  let ones ← point ⟨1,w,call ``Col.not #[w] #[zero.sem]⟩ .not #[zero]
  let lo ← cat ⟨n,w,call ``lower #[w] #[src.sem]⟩ zero src
  let hi ← cat ⟨n,w,prep ``upper⟩ src ones

  let prop := prep ``Col.Sorted
  let sorted ← match knownSorted with
    | some pf =>
      ticket prop (mkApp3 (mkConst ``Cert.mk) (mkApp (mkConst ``Fact) prop) (mkRawNatLit 0) pf)
    | none =>
      -- Compare all pairs
      let bad ← point ⟨n,1,call ``Col.ult #[w] #[hi.sem,lo.sem]⟩ .ult #[hi,lo]
      let good ← point ⟨n,1,prep ``ordered⟩ .not #[bad]
      ticket prop (prep ``sortedOfOrdered) #[← check good]

  let pairs ← if needPairs then point ⟨n,w+w,prep ``pairs⟩ .app #[hi,lo] else pure default
  return { sorted, pairs, keys := ⟨fun _ => (unpacked src).flatten⟩ }

private def rankCost (w k m n : Nat) : Reify.Cost :=
  let t := tagBits (m+1)
  ⟨(72*w+17*t+3*k+12)*n, 240 + 40*Vertical.depth (w+t)⟩

private def hitCost (w k m n : Nat) : Reify.Cost :=
  let t := tagBits (m+1)
  ⟨(22*w+30*t+3*k+8)*n, 150 + 30*Vertical.depth (w+t) + 40*t⟩

/-- If requested and k is sufficient, piggyback lookup on rank and return
the corresponding blocks as well. Source chunking arbitrary; pairs on grid. -/
def rank (d : Desc) (src : Series) (dict : Dictionary) (q : Series) (wantHit : Bool) :
    M (Series × Array Part) := do
  let m := src.n
  let w := src.w
  let k := d.w
  let qs ← q.lanes
  let keys := if (← read).streaming then (unpacked src).flatten else dict.keys.get
  let req := qs.map fun lanes => Engine.ranks keys lanes.get
  let msgs ← dispatch dict.pairs req
  let step := call ``rankBlock #[w,k,m] #[src.sem,q.sem]
  let parts ← chunks d.n fun i s =>
    rowsBlock d s (mkApp step (span s)) #[dict.sorted.id, q.parts[i]!.id, msgs[i]!]
      (Engine.truncate k req[i]!) (rankCost w k m s.len) 1
  let rankCol := ⟨d,parts⟩
  if !wantHit then return (rankCol, #[])
  let prep nm := call nm #[w,k,m] #[src.sem,d.sem]
  let h := ⟨d.n,w,prep ``Col.lookup⟩
  let hits ← chunks d.n fun i s =>
    rowsBlock h s (mkApp (prep ``hitBlock) (span s)) #[parts[i]!.id, msgs[i]!]
      (Engine.hits keys req[i]!) (hitCost w k m s.len) 1
  return (rankCol, hits)

end Build

end OAI.Tactic.SIMD.Backend
