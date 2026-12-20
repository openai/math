module

/-!
Sparse vectors and sparse polynomials (for the `cash` tactic).

Keys for monomials use Kronecker encoding, with a linear hash and degree in the low bits.
Enables cheap multiplication in solver, also multiplying by a
monomial just permutes the trie.

Invariants below assume total degree stays within 2^31; clients using user-supplied
exponents should leave lots of headroom. Of course not trusted; even for the
normalization proofs we use ordinary multiplication, no arithmetic with these keys.
-/

public meta section
namespace OAI.NumberTheory.RankCircuits.Cash

namespace Key

def atom (i : Nat) : Nat :=
  let u := mixHash 317 (mixHash (hash i) (313 * hash i))
  (1 <<< (128 + 32*i)) + (1 <<< 96) + u.toNat

def degree (k : Nat) : Nat := (k >>> 96) &&& 4294967295

/-- Exponent part (starting at pos. 128). -/
def exps (k : Nat) : Nat := k >>> 128

/-- lowbit value. -/
def low (n : Nat) := n - (n &&& (n-1))

/-- Leading variable. -/
def var (k : Nat) : Nat := (low (exps k)).log2 >>> 5

def count (k i : Nat) : Nat :=
  (k >>> (128 + 32*i)) &&& 4294967295

def split (k : Nat) : Nat × Nat × Nat :=
  let i := var k
  let n := count k i
  (i, n, k - (atom i)*n)

end Key

/--
A sparse vector indexed by Nat (usually, polynomial on monomial keys).
Patricia trie on low bits.
-/
inductive Vec where
  | zero
  | one (k : Nat) (value : Rat)
  /-- Both children nonzero. `k` first index, `d` split bit value, `h` cached hash. -/
  | fork (size : Nat) (k d : Nat) (h : UInt64) (x y : Vec)
deriving Inhabited, Repr

namespace Vec

@[inline] def isZero : Vec → Bool
  | .zero => true
  | _ => false

@[inline] def key : Vec → Nat
  | .zero => 0
  | .one k _ | .fork _ k .. => k

@[inline] def size : Vec → Nat
  | .zero => 0
  | .one .. => 1
  | .fork n .. => n

@[inline] def hashed : Vec → UInt64
  | .zero => 0
  | .one k r => mixHash (hash k) (hash r)
  | .fork _ _ _ h .. => h

instance : Hashable Vec := ⟨hashed⟩

def sameVec (x y : Vec) : Bool :=
  match x, y with
  | .one k r, .one j s => k == j && r == s
  | .zero, .zero => true
  | .fork _ _ _ h a b, .fork _ _ _ h' c d => h == h' && sameVec a c && sameVec b d
  | _, _ => false

instance : BEq Vec := ⟨sameVec⟩

@[inline] def split : Vec → Nat
  | .fork _ _ d .. => d
  | _ => 0

def first : Vec → Rat
  | .zero => 0
  | .one _ r => r
  | .fork _ _ _ _ x _ => first x

@[inline] def singleton (k : Nat) (r : Rat) :=
  if r == 0 then Vec.zero else Vec.one k r

@[inline] def right (d k : Nat) := k &&& d != 0

@[inline] def node! (d : Nat) (x y : Vec) : Vec :=
  .fork (x.size+y.size) x.key d (mixHash x.hashed y.hashed) x y

@[inline] def node (d : Nat) (x y : Vec) : Vec :=
  if x.isZero then y else if y.isZero then x else node! d x y

/-- One step of adding two nonzero vectors; `d` = split bit. -/
inductive Step where
  | join (d : Nat) (swap : Bool)
  | same (k : Nat) (r s : Rat)
  | left (d : Nat) (x y : Vec) (side : Bool)
  | right (d : Nat) (x y : Vec) (side : Bool)
  | both (d : Nat) (x y z w : Vec)

@[inline] def step (p q : Vec) : Step := Id.run do
  let u := p.split
  let v := q.split
  let d := Key.low (p.key ^^^ q.key)
  if d != 0 && (u == 0 || d < u) && (v == 0 || d < v) then
    return .join d (right d p.key)
  match p with
  | .fork _ _ u _ x y =>
    if let .fork _ _ v _ z w := q then
      if v == u then return .both u x y z w
      if v < u then return .right v z w (right v p.key)
    return .left u x y (right u q.key)
  | _ =>
    if let .fork _ _ v _ z w := q then return .right v z w (right v p.key)
    return .same p.key p.first q.first

partial def add' (p q : Vec) : Vec :=
  match step p q with
  | .join d false => node! d p q
  | .join d true => node! d q p
  | .same k r s => singleton k (r + s)
  | .left d x y false => node d (add' x q) y
  | .left d x y true => node d x (add' y q)
  | .right d x y false => node d (add' p x) y
  | .right d x y true => node d x (add' p y)
  | .both d x y z w => node d (add' x z) (add' y w)

@[inline] def add (p q : Vec) : Vec :=
  if p.isZero then q else if q.isZero then p else add' p q

def scale' (c : Rat) (p : Vec) : Vec :=
  match p with
  | .zero => .zero
  | .one k r => .one k (c*r)
  | .fork _ _ d _ x y => node! d (scale' c x) (scale' c y)

@[inline] def scale (c : Rat) (p : Vec) : Vec :=
  if c == 1 then p else if c == 0 then .zero else scale' c p

instance : Zero Vec := ⟨.zero⟩
instance : Add Vec := ⟨add⟩
instance : Neg Vec := ⟨scale' (-1)⟩

def shift' (k : Nat) (c : Rat) (p : Vec) : Vec :=
  match p with
  | .zero => .zero
  | .one j r => .one (k+j) (c*r)
  | .fork _ i d _ x y =>
    let x := shift' k c x
    let y := shift' k c y
    if right d (k+i) then node! d y x else node! d x y

@[inline] def splitLeft (p q : Vec) : Bool :=
  p.split != 0 && (q.split == 0 || p.split ≤ q.split)

partial def mul' (p q : Vec) : Vec := Id.run do
  if let .one k r := p then return shift' k r q
  if let .one k r := q then return shift' k r p
  if splitLeft p q then
    if let .fork _ _ _ _ x y := p then return add' (mul' x q) (mul' y q)
  if let .fork _ _ _ _ x y := q then return add' (mul' p x) (mul' p y)
  return zero

@[inline] def mul (p q : Vec) : Vec :=
  if p.isZero || q.isZero then zero else mul' p q

instance : Mul Vec := ⟨mul⟩

@[inline] def const (r : Rat) := singleton 0 r
@[inline] def var (k : Nat) := one k 1
instance : One Vec := ⟨var 0⟩

@[inline] def asConst? : Vec → Option Rat
 | .zero => some 0
 | .one 0 r => some r
 | _ => none

/-- Monic representative mod scaling, and multiplier. -/
def monic (v : Vec) : Vec × Rat :=
  let c := v.first
  (scale c.inv v, if c == 0 then 1 else c)

def fold {α : Type} (f : α → Nat → Rat → α) (a : α) : Vec → α
  | .zero => a
  | .one k r => f a k r
  | .fork _ _ _ _ x y => fold f (fold f a x) y

end Vec
