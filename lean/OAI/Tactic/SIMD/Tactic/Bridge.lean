module
public import OAI.Tactic.SIMD.Packed
public import OAI.Tactic.SIMD.Term
public import OAI.Tactic.SIMD.Column

/-!
# Single-index checks

Compile the reified term at once across all rows (free variable `i`).
We use variable nodes for the index, truncated to a sufficient
width, and interpret the lookup labels directly as functions.

`Bridge` connects terms to column semantics. Then `finish` combines
the correctness of reification (under `i < n`), this bridge, and the
verification (the relevant column is all ones).
-/

@[expose] public section
namespace OAI.Tactic.SIMD.Tactic

def Var (_ : Nat) := Unit
def vars (i : Nat) : ∀ {w}, Var w → BitVec w :=
  fun _ => BitVec.ofNat _ i
def luts {w} (f : Col w) := f
def label (α) [Codec α] (t : Table α) : Col (Codec.width α) :=
  fun i => Codec.encode (t.row i)

local notation "Term" => Tm Var Col

theorem bound (w n i : Nat) (hi : i < n) (h : n.ble (1 <<< w) = true) :
    (Tm.eval (vars i) luts (Tm.var () : Term w)).toNat = i := by
  change (BitVec.ofNat w i).toNat = i
  rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt]
  apply Nat.lt_of_lt_of_le hi
  simpa [Nat.shiftLeft_eq] using h

theorem packed (α) [Codec α] (n x) (i) :
    label α (Table.packed n x) i = Col.get n (lane n _ x) i :=
  Codec.encode_decode _

def Bridge {w} (t : Term w) (f : Col w) : Prop :=
  (fun i => t.eval (vars i) luts) = f

theorem finish (n : Nat) (p : (i : Nat) → i < n → Prop) (t : Term 1) (f : Col 1)
    (hr : ∀ i h, t.eval (vars i) luts = 1 ↔ p i h)
    (hb : Bridge t f) (ok : Col.All n f) :
    ∀ i h, p i h :=
  fun i hi => (hr i hi).mp ((congrFun hb i).trans (ok i hi))

namespace Bridge

theorem var (w) : Bridge (.var ()) (Col.index w) := rfl

theorem lookup (w k m) (lut data : Col w) (h : ∀ i, lut i = Col.get m data i)
    (t : Term k) (f) (ht : Bridge t f) :
    Bridge (.lookup lut t) (Col.lookup w k m data f) := by
  unfold Bridge at *
  subst f
  funext i
  exact h _

theorem lit (w c) : Bridge (.lit w c) (Col.lit w c) := rfl

theorem extract (w s l) (a : Term w) (x) (ha : Bridge a x) :
    Bridge (.extract s l a) (Col.extract w s l x) := by unfold Bridge at *; subst_vars; rfl

theorem not (w) (a : Term w) (x) (ha : Bridge a x) :
    Bridge (.not a) (Col.not w x) := by unfold Bridge at *; subst_vars; rfl

theorem mux (w) (p : Term 1) (a b : Term w) (c x y)
    (hp : Bridge p c) (ha : Bridge a x) (hb : Bridge b y) :
    Bridge (.mux p a b) (Col.mux w c x y) := by unfold Bridge at *; subst_vars; rfl

section
variable (w k : Nat) (a : Term w) (b : Term k) (x : Col w) (y : Col k)
    (ha : Bridge a x) (hb : Bridge b y)
include ha hb

theorem app : Bridge (.app a b) (Col.app w k x y) := by unfold Bridge at *; subst_vars; rfl

theorem shl : Bridge (.shl a b) (Col.shl w k x y) := by unfold Bridge at *; subst_vars; rfl

theorem lshr : Bridge (.lshr a b) (Col.lshr w k x y) := by unfold Bridge at *; subst_vars; rfl

end

section
variable (w : Nat) (a : Term w) (b : Term w) (x : Col w) (y : Col w)
    (ha : Bridge a x) (hb : Bridge b y)
include ha hb

theorem and : Bridge (.and a b) (Col.and w x y) := by unfold Bridge at *; subst_vars; rfl

theorem or : Bridge (.or a b) (Col.or w x y) := by unfold Bridge at *; subst_vars; rfl

theorem xor : Bridge (.xor a b) (Col.xor w x y) := by unfold Bridge at *; subst_vars; rfl

theorem add : Bridge (.add a b) (Col.add w x y) := by unfold Bridge at *; subst_vars; rfl

theorem sub : Bridge (.sub a b) (Col.sub w x y) := by unfold Bridge at *; subst_vars; rfl

theorem mul : Bridge (.mul a b) (Col.mul w x y) := by unfold Bridge at *; subst_vars; rfl

theorem udiv : Bridge (.udiv a b) (Col.udiv w x y) := by unfold Bridge at *; subst_vars; rfl

theorem umod : Bridge (.umod a b) (Col.umod w x y) := by unfold Bridge at *; subst_vars; rfl

theorem eq : Bridge (.eq a b) (Col.eq w x y) := by unfold Bridge at *; subst_vars; rfl

theorem ult : Bridge (.ult a b) (Col.ult w x y) := by unfold Bridge at *; subst_vars; rfl

end

end Bridge

end OAI.Tactic.SIMD.Tactic
