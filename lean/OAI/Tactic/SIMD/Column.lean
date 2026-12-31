module
public import OAI.Tactic.SIMD.Lane

/-!
# Columns

Scalar semantics of a DAG of column operations. A column has a width
and, externally, a row count. Out-of-bounds contents are immaterial;
`Col.get` zero-extends by definition.

The SIMD backend proves assertions on columns using reduction on
vertically packed chunks. Input columns can be formed with `lane`
(one chunk) and `Col.cat`.
-/

@[expose] public section
namespace OAI.Tactic.SIMD

abbrev Col (w : Nat) := Nat → BitVec w

namespace Col

def get {w} (n : Nat) (f : Col w) (idx : Nat) : BitVec w :=
  if idx < n then f idx else 0

def cat {w} (m : Nat) (f g : Col w) : Col w :=
  fun i => if i < m then f i else g (i-m)

def drop {w} (s : Nat) (f : Col w) : Col w :=
  fun i => f (s+i)

def index (w : Nat) : Col w :=
  fun i => BitVec.ofNat w i

def lookup (w k m : Nat) (f : Col w) (idx : Col k) : Col w :=
  fun i => get m f (idx i).toNat

def lit (w c : Nat) : Col w :=
  fun _ => BitVec.ofNat w c

def app (w k : Nat) (x : Col w) (y : Col k) : Col (w+k) :=
  fun i => (x i) ++ (y i)

def extract (w start len : Nat) (x : Col w) : Col len :=
  fun i => (x i).extractLsb' start len

def mux (w : Nat) (x : Col 1) (y : Col w) (z : Col w) : Col w :=
  fun i => cond (x i)[0] (y i) (z i)

def not (w : Nat) (x : Col w) : Col w :=
  fun i => ~~~(x i)

def and (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) &&& (y i)

def or (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) ||| (y i)

def xor (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) ^^^ (y i)

def add (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) + (y i)

def sub (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) - (y i)

def mul (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) * (y i)

def udiv (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) / (y i)

def umod (w : Nat) (x : Col w) (y : Col w) : Col w :=
  fun i => (x i) % (y i)

def eq (w : Nat) (x : Col w) (y : Col w) : Col 1 :=
  fun i => BitVec.ofBool ((x i) == (y i))

def ult (w : Nat) (x : Col w) (y : Col w) : Col 1 :=
  fun i => BitVec.ofBool (BitVec.ult (x i) (y i))

def shl (w k : Nat) (x : Col w) (y : Col k) : Col w :=
  fun i => (x i) <<< (y i).toNat

def lshr (w k : Nat) (x : Col w) (y : Col k) : Col w :=
  fun i => (x i) >>> (y i).toNat

/-- Change of representation. -/
def Agree {w} (n : Nat) (f g : Col w) : Prop :=
  ∀ i, i < n → f i = g i

/-- Assertion for the SIMD backend to verify. -/
def All (n : Nat) (f : Col 1) : Prop :=
  ∀ i, i < n → f i = 1

end Col
end OAI.Tactic.SIMD
