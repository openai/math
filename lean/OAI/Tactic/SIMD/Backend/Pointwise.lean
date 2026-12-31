module
public import OAI.Tactic.SIMD.Backend.Cert
public import OAI.Tactic.SIMD.Vertical

/-! Chunk validity through scalar operations. -/

@[expose] public section
namespace OAI.Tactic.SIMD.Backend

def indices (w a n : Nat) :=
  Vertical.add n w (Vertical.broadcast n w a) (Vertical.iota n w)

theorem lane_indices {w a n i : Nat} (hi : i < n) :
    lane n w (indices w a n) i = BitVec.ofNat w (a+i) := by
  rw [indices, Vertical.lane_add hi, Vertical.lane_broadcast hi, Vertical.lane_iota hi,
    BitVec.ofNat_add]

namespace Block

def index (w : Nat) (n a : Nat) : Block w (Col.index w) ⟨a,n⟩ :=
  ⟨indices w a n, fun _ hi => lane_indices hi⟩

def lit (w c : Nat) (n a : Nat) :
    Block w (Col.lit w c) ⟨a,n⟩ :=
  ⟨Vertical.broadcast n w c, by
    intro i hi
    unfold Col.lit
    rw [Vertical.lane_broadcast hi]⟩

def app (w k : Nat) (x : Col w) (y : Col k) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block k y ⟨a,n⟩) :
    Block (w+k) (Col.app w k x y) ⟨a,n⟩ :=
  ⟨Vertical.append n w k ux.val uy.val, by
    intro i hi
    unfold Col.app
    rw [Vertical.lane_append hi, ux.proof i hi, uy.proof i hi]⟩

def extract (w start len : Nat) (x : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) :
    Block len (Col.extract w start len x) ⟨a,n⟩ :=
  ⟨Vertical.extract n w start len ux.val, by
    intro i hi
    unfold Col.extract
    rw [Vertical.lane_extract hi, ux.proof i hi]⟩

def mux (w : Nat) (x : Col 1) (y : Col w) (z : Col w) (n a : Nat)
    (ux : Block 1 x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) (uz : Block w z ⟨a,n⟩) :
    Block w (Col.mux w x y z) ⟨a,n⟩ :=
  ⟨Vertical.mux n w ux.val uy.val uz.val, by
    intro i hi
    unfold Col.mux
    rw [Vertical.lane_mux hi, ux.proof i hi, uy.proof i hi, uz.proof i hi]⟩

def not (w : Nat) (x : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) :
    Block w (Col.not w x) ⟨a,n⟩ :=
  ⟨Vertical.not n w ux.val, by
    intro i hi
    unfold Col.not
    rw [Vertical.lane_not hi, ux.proof i hi]⟩

def and (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.and w x y) ⟨a,n⟩ :=
  ⟨Nat.land ux.val uy.val, by
    intro i hi
    unfold Col.and
    rw [Vertical.lane_and hi, ux.proof i hi, uy.proof i hi]⟩

def or (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.or w x y) ⟨a,n⟩ :=
  ⟨Nat.lor ux.val uy.val, by
    intro i hi
    unfold Col.or
    rw [Vertical.lane_or hi, ux.proof i hi, uy.proof i hi]⟩

def xor (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.xor w x y) ⟨a,n⟩ :=
  ⟨Nat.xor ux.val uy.val, by
    intro i hi
    unfold Col.xor
    rw [Vertical.lane_xor hi, ux.proof i hi, uy.proof i hi]⟩

def add (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.add w x y) ⟨a,n⟩ :=
  ⟨Vertical.add n w ux.val uy.val, by
    intro i hi
    unfold Col.add
    rw [Vertical.lane_add hi, ux.proof i hi, uy.proof i hi]⟩

def sub (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.sub w x y) ⟨a,n⟩ :=
  ⟨Vertical.sub n w ux.val uy.val, by
    intro i hi
    unfold Col.sub
    rw [Vertical.lane_sub hi, ux.proof i hi, uy.proof i hi]⟩

def mul (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.mul w x y) ⟨a,n⟩ :=
  ⟨Vertical.mul n w ux.val uy.val, by
    intro i hi
    unfold Col.mul
    rw [Vertical.lane_mul hi, ux.proof i hi, uy.proof i hi]⟩

def udiv (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.udiv w x y) ⟨a,n⟩ :=
  ⟨Vertical.udiv n w ux.val uy.val, by
    intro i hi
    unfold Col.udiv
    rw [Vertical.lane_udiv hi, ux.proof i hi, uy.proof i hi]⟩

def umod (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block w (Col.umod w x y) ⟨a,n⟩ :=
  ⟨Vertical.umod n w ux.val uy.val, by
    intro i hi
    unfold Col.umod
    rw [Vertical.lane_umod hi, ux.proof i hi, uy.proof i hi]⟩

def eq (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block 1 (Col.eq w x y) ⟨a,n⟩ :=
  ⟨Vertical.eq n w ux.val uy.val, by
    intro i hi
    unfold Col.eq
    rw [Vertical.lane_eq hi, ux.proof i hi, uy.proof i hi]⟩

def ult (w : Nat) (x : Col w) (y : Col w) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block w y ⟨a,n⟩) :
    Block 1 (Col.ult w x y) ⟨a,n⟩ :=
  ⟨Vertical.ult n w ux.val uy.val, by
    intro i hi
    unfold Col.ult
    rw [Vertical.lane_ult hi, ux.proof i hi, uy.proof i hi]⟩

def shl (w k : Nat) (x : Col w) (y : Col k) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block k y ⟨a,n⟩) :
    Block w (Col.shl w k x y) ⟨a,n⟩ :=
  ⟨Vertical.shl n w k ux.val uy.val, by
    intro i hi
    unfold Col.shl
    rw [Vertical.lane_shl hi, ux.proof i hi, uy.proof i hi]⟩

def lshr (w k : Nat) (x : Col w) (y : Col k) (n a : Nat)
    (ux : Block w x ⟨a,n⟩) (uy : Block k y ⟨a,n⟩) :
    Block w (Col.lshr w k x y) ⟨a,n⟩ :=
  ⟨Vertical.lshr n w k ux.val uy.val, by
    intro i hi
    unfold Col.lshr
    rw [Vertical.lane_lshr hi, ux.proof i hi, uy.proof i hi]⟩

end Block
end OAI.Tactic.SIMD.Backend
