module
public import OAI.Tactic.SIMD.Backend.Build
public import OAI.Tactic.SIMD.Backend.Slide
public meta import OAI.Tactic.SIMD.Backend.Slide

/-!
# Building columns: chunk boundaries and inputs
-/

public meta section
namespace OAI.Tactic.SIMD.Backend

open Lean

namespace Build

def sliceEval (w m off n : Nat) (xs : Array Nat) :=
  Vertical.Rows.slice w m off n xs[0]!
def joinEval (w m n : Nat) (xs : Array Nat) :=
  Vertical.Rows.join w m n xs[0]! xs[1]!
def slideEval (w n off : Nat) (xs : Array Nat) :=
  slideRows w n off xs[0]! xs[1]!

def sliceCost (w m n : Nat) : Reify.Cost :=
  let d := Vertical.depth w
  if Vertical.Rows.recursiveSlice m then
    ⟨((d+5)*m + (2*d+3)*n)*w, 10*2^d+40⟩
  else ⟨(6*d+3)*w*m, 25*d+30⟩

def joinCost (w n : Nat) : Reify.Cost :=
  let d := Vertical.depth w
  if Vertical.Rows.recursiveJoin n then
    ⟨(3*d+8)*w*n, 12*2^d+50⟩
  else ⟨(12*d+11)*w*n, 55*d+60⟩

private def reblockStep (nm : Name) (d : Desc) (ns : Array Nat) : Expr :=
  mkAppN (call nm #[d.w] #[d.sem]) (ns.map mkRawNatLit)

private def slice (d : Desc) (x : Part) (s : Span) : M Part := do
  if x.len == s.len then return x
  let off := s.start-x.start
  block d s (reblockStep ``Block.slice d #[x.start,x.len,off,s.len]) #[x.toRef]
    (sliceEval d.w x.len off s.len) (sliceCost d.w x.len s.len) 1

private def join (d : Desc) (x y : Part) : M Part :=
  let n := x.len + y.len
  block d ⟨x.start,n⟩ (reblockStep ``Block.join d #[x.start,x.len,y.len]) #[x.toRef,y.toRef]
    (joinEval d.w x.len y.len) (joinCost d.w n)

/-- Read nonempty subrange out of one/two grid blocks. -/
def readBlock (t : Series) (s : Span) : M Part := do
  let d := t.toDesc
  let j := s.start / (← read).rows
  let x := t.parts[j]!
  let off := s.start-x.start
  let k := x.len-off
  if s.len ≤ k then return ← slice d x s
  let y := t.parts[j+1]!
  if x.len == s.len && y.len == s.len then
    block d s (reblockStep ``Block.slide d #[x.start,x.len,off]) #[x.toRef,y.toRef]
      (slideEval d.w x.len off) ⟨12*d.w*s.len+s.len, 30+12*Vertical.depth d.w⟩ 1
  else
    join d (← slice d x ⟨s.start,k⟩) (← slice d y ⟨y.start,s.len-k⟩)

/-- Concatenate rows. -/
def cat (d : Desc) (x y : Series) : M Series := do
  let prep nm := call nm #[d.w,x.n] #[x.sem,y.sem]
  let left := prep ``Block.catLeft
  let right := prep ``Block.catRight
  let fromX s := do
    let a ← readBlock x s
    block d s (mkApp left (span s)) #[a.toRef] pass 0 1
  let fromY (s : Span) := do
    let z := ⟨s.start-x.n, s.len⟩
    let a ← readBlock y z
    block d s (mkApp right (span z)) #[a.toRef] pass
  let parts ← chunks d.n fun _ s => do
    if s.start >= x.n then fromY s
    else if s.start+s.len ≤ x.n then fromX s
    else
      let k := x.n-s.start
      join d (← fromX ⟨s.start,k⟩) (← fromY ⟨x.n,s.len-k⟩)
  return ⟨d, parts⟩

def drop (d : Desc) (x : Series) (k : Nat) : M Series := do
  let step := call ``Block.offset #[d.w,k] #[x.sem]
  let parts ← chunks d.n fun _ s => do
    let a ← readBlock x ⟨k+s.start,s.len⟩
    block d s (mkApp step (span s)) #[a.toRef] pass
  return ⟨d, parts⟩

def transfer (d : Desc) (x : Series) (proof : Expr) : M Series := do
  let step := call ``Block.transfer #[d.w,d.n] #[x.sem,d.sem,proof]
  let parts ← x.parts.mapM fun a =>
    block d a.toSpan (mkApp step (span a.toSpan)) #[a.toRef] pass 0 1
  return ⟨d, parts⟩

private def input (d : Desc) (s : Span) (x : Nat) (e : Expr) (cost : Nat) (step : Expr) :
    M Part :=
  block d s step #[] (fun _ => x) ⟨d.w*s.len+cost, 5⟩ 0 (some ⟨e,cost⟩)

/-- Single piece (if nonempty), possibly off grid. -/
def packed (d : Desc) (x : Nat) (e : Expr) (cost : Nat) : M Series := do
  if d.n == 0 then return ⟨d, #[]⟩
  let step := call ``Block.packed #[d.w,d.n] #[e]
  return ⟨d, #[← input d ⟨0,d.n⟩ x e cost step]⟩

/-- Raw pieces; possibly off grid. -/
def importImage (d : Desc) (im : Image) : M Series := do
  let mut parts := #[]
  let mut start := 0
  for p in im do
    let s := ⟨start,p.len⟩
    let spec := call ``Valid #[d.w] #[d.sem, span s]
    let step := mkApp3 (mkConst ``Cert.mk) spec p.term p.proof
    parts := parts.push (← input d s p.val p.term p.cost step)
    start := start+p.len
  return ⟨d, parts⟩

/-- Split nonempty part along grid boundaries. -/
private partial def splitBlock (d : Desc) (rows : Nat) (x : Part) : M (Array Part) := do
  let i := x.start / rows
  let j := (x.start+x.len+rows-1) / rows
  if i+1 == j then return #[x]
  let k := ((i+j)/2)*rows - x.start
  let l ← splitBlock d rows (← slice d x ⟨x.start,k⟩)
  let r ← splitBlock d rows (← slice d x ⟨x.start+k,x.len-k⟩)
  return l ++ r

private partial def joinMany (d : Desc) (xs : Array Part) (i j : Nat) : M Part := do
  if i+1 == j then return xs[i]!
  let mid := (i+j)/2
  join d (← joinMany d xs i mid) (← joinMany d xs mid j)

/-- Convert arbitrary chunking to specified grid. -/
def reblock (t : Series) (rows : Nat) : M Series := do
  if t.parts.all (fun x => x.len == min rows (t.n-x.start)) then return t
  let d := t.toDesc
  let mut parts := #[]
  let mut pending := #[]
  for p in t.parts do
    for x in ← splitBlock d rows p do
      pending := pending.push x
      let start := x.start+x.len
      if start % rows == 0 || start == d.n then
        parts := parts.push (← joinMany d pending 0 pending.size)
        pending := #[]
  return ⟨d, parts⟩

end Build

end OAI.Tactic.SIMD.Backend
