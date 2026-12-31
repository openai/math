module

public import OAI.Tactic.RelationalAlgebra.Op
public import OAI.Tactic.SIMD.Reify
public import OAI.Tactic.SIMD.Packed

@[expose] public section

namespace OAI.Tactic.RelationalAlgebra.Front

open SIMD

/-!
# Bridging SIMD reifier output to RelationalAlgebra syntax

Reification proves statements about `Tm.eval`. RelationalAlgebra instead uses direct
scalar expressions. Rather than rely on conversion wholesale (which
could e.g. unfold very large shared expressions), we can use one of
these bridge lemmas at each node of a DAG.
-/

def vars {w : Nat} (x : BitVec w) := x
def luts {w : Nat} (f : Col w) := f

def encoded (α : Type) [Codec α] (t : Table α) : Col (Codec.width α) :=
  fun i => Codec.encode (t.row i)

def decoded (α : Type) [Codec α] (n : Nat) (f : Col (Codec.width α)) : Table α :=
  ⟨n, fun i => Codec.decode (Col.get n f i)⟩

theorem encoded_decoded (α : Type) [Codec α] (n : Nat) (f : Col (Codec.width α)) :
    encoded α (decoded α n f) = Col.get n f :=
  funext fun _ => Codec.encode_decode _

namespace Bridge

local notation "E" => Tm.eval vars luts
local notation "T" => Tm BitVec Col

theorem var (w) (x : BitVec w) : E (.var x) = x := rfl

theorem row (w k n) (f : Col w) (g : Col w) (h : g = Col.get n f)
    (i : T k) (a) (ha : E i = a) :
    E (.lookup g i) = Op.row w k n f a := by
  rw [Tm.eval, h, ha]; rfl

theorem lit (w c d) (h : Op.lit w c = Op.lit w d) :
    E (.lit w c) = Op.lit w d := h

theorem not (w) (x : T w) (a) (ha : E x = a) :
    E (.not x) = Op.not w a := by rw [Tm.eval, ha]; rfl

theorem extract (w s l) (x : T w) (a) (ha : E x = a) :
    E (.extract s l x) = Op.extract w s l a := by rw [Tm.eval, ha]; rfl

theorem mux (w) (x : T 1) (y z : T w) (a b c)
    (ha : E x = a) (hb : E y = b) (hc : E z = c) :
    E (.mux x y z) = Op.mux w a b c := by rw [Tm.eval, ha, hb, hc]; rfl

section
variable (w : Nat) (x : T w) (y : T w) (a : BitVec w) (b : BitVec w)
    (ha : E x = a) (hb : E y = b)
include ha hb

theorem and : E (.and x y) = Op.and w a b := by rw [Tm.eval, ha, hb]; rfl
theorem or : E (.or x y) = Op.or w a b := by rw [Tm.eval, ha, hb]; rfl
theorem xor : E (.xor x y) = Op.xor w a b := by rw [Tm.eval, ha, hb]; rfl
theorem eq : E (.eq x y) = Op.eq w a b := by rw [Tm.eval, ha, hb]; rfl
theorem ult : E (.ult x y) = Op.ult w a b := by rw [Tm.eval, ha, hb]; rfl
theorem add : E (.add x y) = Op.add w a b := by rw [Tm.eval, ha, hb]; rfl
theorem sub : E (.sub x y) = Op.sub w a b := by rw [Tm.eval, ha, hb]; rfl
theorem mul : E (.mul x y) = Op.mul w a b := by rw [Tm.eval, ha, hb]; rfl
theorem udiv : E (.udiv x y) = Op.udiv w a b := by rw [Tm.eval, ha, hb]; rfl
theorem umod : E (.umod x y) = Op.umod w a b := by rw [Tm.eval, ha, hb]; rfl
end

section
variable (w k : Nat) (x : T w) (y : T k) (a : BitVec w) (b : BitVec k)
    (ha : E x = a) (hb : E y = b)
include ha hb

theorem app : E (.app x y) = Op.app w k a b := by rw [Tm.eval, ha, hb]; rfl
theorem shl : E (.shl x y) = Op.shl w k a b := by rw [Tm.eval, ha, hb]; rfl
theorem lshr : E (.lshr x y) = Op.lshr w k a b := by rw [Tm.eval, ha, hb]; rfl
end

theorem data (w) (x : T w) (a b) (ha : E x = a) (hb : E x = b) :
    a = b := ha.symm.trans hb

theorem prop (x : T 1) (a) (p : Prop) (ha : E x = a) (hp : E x = 1 ↔ p) :
    a = Op.lit 1 1 ↔ p := ha ▸ hp

theorem nat (w) (x : T w) (a n) (ha : E x = a) (hn : (E x).toNat = n) :
    a.toNat = n := ha ▸ hn

end Bridge
