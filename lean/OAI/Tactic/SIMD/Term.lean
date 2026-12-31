module

/-!
# Reification target

A small typed DSL of word operations. The width is explicit and can be zero.
Use width 1 for Boolean values (`BitVec.ofBool`). Variable and lookup labels
are width-indexed; lookups are total functions of naturals, given an unsigned index.
-/

@[expose] public section
namespace OAI.Tactic.SIMD

inductive Tm (Var Lut : Nat → Type) : Nat → Type where
  | var {w} (v : Var w) : Tm Var Lut w
  | lookup {w k} (lut : Lut w) (i : Tm Var Lut k) : Tm Var Lut w
  | lit (w k : Nat) : Tm Var Lut w
  | app {w k} (x : Tm Var Lut w) (y : Tm Var Lut k) : Tm Var Lut (w + k)
  | extract {w} (start len : Nat) (x : Tm Var Lut w) : Tm Var Lut len
  | mux {w} (c : Tm Var Lut 1) (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | not {w} (x : Tm Var Lut w) : Tm Var Lut w
  | and {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | or {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | xor {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | eq {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut 1
  | ult {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut 1
  | add {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | sub {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | mul {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | udiv {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | umod {w} (x : Tm Var Lut w) (y : Tm Var Lut w) : Tm Var Lut w
  | shl {w k} (x : Tm Var Lut w) (y : Tm Var Lut k) : Tm Var Lut w
  | lshr {w k} (x : Tm Var Lut w) (y : Tm Var Lut k) : Tm Var Lut w

variable {Var Lut : Nat → Type}

def Tm.eval (vars : ∀ {w}, Var w → BitVec w)
    (luts : ∀ {w}, Lut w → Nat → BitVec w) : {w : Nat} → Tm Var Lut w → BitVec w
  | _, .var v => vars v
  | _, .lookup lut i => luts lut (Tm.eval vars luts i).toNat
  | _, .lit w k => BitVec.ofNat w k
  | _, .app x y => Tm.eval vars luts x ++ Tm.eval vars luts y
  | _, .extract s l x => (Tm.eval vars luts x).extractLsb' s l
  | _, .mux c x y => cond (Tm.eval vars luts c)[0] (Tm.eval vars luts x) (Tm.eval vars luts y)
  | _, .not x => ~~~(Tm.eval vars luts x)
  | _, .and x y => Tm.eval vars luts x &&& Tm.eval vars luts y
  | _, .or x y => Tm.eval vars luts x ||| Tm.eval vars luts y
  | _, .xor x y => Tm.eval vars luts x ^^^ Tm.eval vars luts y
  | _, .eq x y => BitVec.ofBool (Tm.eval vars luts x == Tm.eval vars luts y)
  | _, .ult x y => BitVec.ofBool ((Tm.eval vars luts x).ult (Tm.eval vars luts y))
  | _, .add x y => Tm.eval vars luts x + Tm.eval vars luts y
  | _, .sub x y => Tm.eval vars luts x - Tm.eval vars luts y
  | _, .mul x y => Tm.eval vars luts x * Tm.eval vars luts y
  | _, .udiv x y => Tm.eval vars luts x / Tm.eval vars luts y
  | _, .umod x y => Tm.eval vars luts x % Tm.eval vars luts y
  | _, .shl x y => Tm.eval vars luts x <<< (Tm.eval vars luts y).toNat
  | _, .lshr x y => Tm.eval vars luts x >>> (Tm.eval vars luts y).toNat

end OAI.Tactic.SIMD
