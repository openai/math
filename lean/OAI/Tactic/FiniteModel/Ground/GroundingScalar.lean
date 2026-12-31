module

public import OAI.Tactic.FiniteModel.Low.Word
public import OAI.Tactic.SIMD.Column
public import OAI.Tactic.SIMD.Reify.OptimizeEquiv

/-! Encoding evaluation of word expressions by SIMD columns. -/

@[expose] public section
namespace OAI.Tactic.FiniteModel.Ground
open Low SIMD

structure Base where
  lot : Col 32
  width : Nat
  arg : Col width

structure Frame where
  base : Base
  width : Nat
  idx : Col width

def Frame.top (base : Base) : Frame := ⟨base,0,Col.lit 0 0⟩

def Frame.env (e : Frame) (i : Nat) : Env :=
  ⟨e.base.lot i, (e.base.arg i).toNat, (e.idx i).toNat⟩

def Runs (n : Nat) (e : Frame) {w} (t : Word w) (v : Col w) : Prop :=
  ∀ i, i < n → eval (e.env i) t = v i

namespace Runs

variable (n : Nat) (e : Frame)

theorem lot : Runs n e (.var .lot) e.base.lot := by
  intro i _
  rw [eval,Tm.eval]
  rfl

theorem idx (w) : Runs n e (.var (.idx w)) (Col.extract e.width 0 w e.idx) := by
  intro i _
  rw [eval,Tm.eval]
  rfl

theorem piece (w s) :
    Runs n e (.var (.piece w s)) (Col.extract e.base.width s w e.base.arg) := by
  intro i _
  rw [eval,Tm.eval]
  rfl

theorem lit (w k) : Runs n e (.lit w k) (Col.lit w k) := by
  intro i _
  rw [eval,Tm.eval]
  rfl

theorem lookup (w k : Nat) (f : Lut w) (t : Word k) (v : Col k)
    (h : Runs n e t v) (m) (a : Col w) (hf : f = Col.get m a) :
    Runs n e (.lookup f t) (Col.lookup w k m a v) := by
  intro i hi
  have := h i hi
  unfold eval at *
  rw [Tm.eval, this, hf]
  rfl

theorem original (w : Nat) (s t : Word w) (v : Col w)
    (h : Runs n e t v) (he : Reify.Optimize.Same t s) :
    Runs n e s v := by
  intro i hi
  rw [← h i hi, eval, eval, he.eq]

local macro "un" h:ident : term =>
  `(by
    intro i hi
    have h := $h i hi
    unfold eval at *
    rw [Tm.eval, h]
    rfl)

theorem extract (w s l) (x : Word w) (u : Col w) (h : Runs n e x u) :
    Runs n e (.extract s l x) (Col.extract w s l u) := un h

theorem not (w) (x : Word w) (u : Col w) (h : Runs n e x u) :
    Runs n e (.not x) (Col.not w u) := un h

theorem mux (w) (x : Word 1) (y z : Word w) (a : Col 1) (b c : Col w)
    (hx : Runs n e x a) (hy : Runs n e y b) (hz : Runs n e z c) :
    Runs n e (.mux x y z) (Col.mux w a b c) := by
  intro i hi
  have h := hx i hi
  have h' := hy i hi
  have h'' := hz i hi
  unfold eval at *
  rw [Tm.eval,h,h',h'']
  rfl

local macro "bin" h:ident k:ident : term =>
  `(by
    intro i hi
    have h := $h i hi
    have k := $k i hi
    unfold eval at *
    rw [Tm.eval, h, k]
    rfl)

section
variable (w : Nat) (x : Word w) (y : Word w)
  (a : Col w) (b : Col w) (h : Runs n e x a) (k : Runs n e y b)
include h k

theorem and : Runs n e (.and x y) (Col.and w a b) := bin h k
theorem or : Runs n e (.or x y) (Col.or w a b) := bin h k
theorem xor : Runs n e (.xor x y) (Col.xor w a b) := bin h k
theorem add : Runs n e (.add x y) (Col.add w a b) := bin h k
theorem sub : Runs n e (.sub x y) (Col.sub w a b) := bin h k
theorem mul : Runs n e (.mul x y) (Col.mul w a b) := bin h k
theorem udiv : Runs n e (.udiv x y) (Col.udiv w a b) := bin h k
theorem umod : Runs n e (.umod x y) (Col.umod w a b) := bin h k
theorem eq : Runs n e (.eq x y) (Col.eq w a b) := bin h k
theorem ult : Runs n e (.ult x y) (Col.ult w a b) := bin h k

end

section
variable (w v : Nat) (x : Word w) (y : Word v)
  (a : Col w) (b : Col v) (h : Runs n e x a) (k : Runs n e y b)
include h k

theorem app : Runs n e (.app x y) (Col.app w v a b) := bin h k
theorem shl : Runs n e (.shl x y) (Col.shl w v a b) := bin h k
theorem lshr : Runs n e (.lshr x y) (Col.lshr w v a b) := bin h k

end

end Runs
end OAI.Tactic.FiniteModel.Ground
