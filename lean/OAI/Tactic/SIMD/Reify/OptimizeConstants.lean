module

public import OAI.Tactic.SIMD.Reify.OptimizeEquiv

/-!
Constant-fold lemmas. `Same new old` rewrites from `old` to `new`.
After Var Lut, lemma arguments are the `Node.head` parameters followed by
the child literal values. Mux and shifts have stronger rules (one child literal)
elsewhere. Compute closed expressions with naturals on the new side.
-/

public section

namespace OAI.Tactic.SIMD.Reify.Optimize

variable {Var Lut : Nat → Type}
local notation "T" => Tm Var Lut

@[expose] def radix (w : Nat) := 1 <<< w
@[expose] def cut (w x : Nat) := x % radix w
theorem radix_eq (w : Nat) : radix w = 2^w := Nat.one_shiftLeft _

namespace Fold

local notation "L" => @Tm.lit Var Lut

private theorem introNat {w a} {t : T w}
    (h : ∀ v l, (t.eval v l).toNat = a) : Same (L w a) t :=
  ⟨fun v l => by rw [Tm.eval, BitVec.toNat_ofNat, ← h v l, Nat.mod_eq_of_lt (BitVec.isLt _)]⟩

local macro "folding" : tactic =>
  `(tactic| (apply introNat; intros; unfold cut; simp only [radix_eq]; rfl))

theorem lit (w x) : Same (L w (cut w x)) (L w x) := by folding

theorem app (w k x y) :
    Same (L (w+k) (cut w x <<< k ||| cut k y)) (.app (L w x) (L k y)) := by folding

theorem extract (w s n x) :
    Same (L n (cut n (cut w x >>> s))) (.extract s n (L w x)) := by folding

theorem not (w x) :
    Same (L w (radix w - 1 - cut w x)) (.not (L w x)) := by
  apply introNat; intros
  rw [Tm.eval, Tm.eval, BitVec.toNat_not, BitVec.toNat_ofNat, cut, radix_eq]

variable (w x y : Nat)
local notation "X" => L w x
local notation "Y" => L w y
local notation "a" => cut w x
local notation "b" => cut w y

theorem and : Same (L w (a &&& b)) (.and X Y) := by folding
theorem or : Same (L w (a ||| b)) (.or X Y) := by folding
theorem xor : Same (L w (a ^^^ b)) (.xor X Y) := by folding
theorem add : Same (L w (cut w (a+b))) (.add X Y) := by folding
theorem sub : Same (L w (cut w (radix w - b + a))) (.sub X Y) := by folding
theorem mul : Same (L w (cut w (a*b))) (.mul X Y) := by folding
theorem udiv : Same (L w (a/b)) (.udiv X Y) := by folding
theorem umod : Same (L w (a%b)) (.umod X Y) := by folding
theorem eq : Same (L 1 (a == b).toNat) (.eq X Y) := by
  apply introNat; intros
  simp only [Tm.eval, BitVec.toNat_ofBool]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  rw [beq_iff_eq, beq_iff_eq, ← BitVec.toNat_inj]
  simp [cut, radix_eq]

theorem ult : Same (L 1 (Nat.blt a b).toNat) (.ult X Y) := by
  apply introNat; intros
  simp only [Tm.eval, BitVec.toNat_ofBool]
  apply congrArg Bool.toNat
  apply Bool.eq_iff_iff.mpr
  simp only [BitVec.ult_iff_toNat_lt, BitVec.toNat_ofNat, cut, radix_eq]
  simp

end Fold

end OAI.Tactic.SIMD.Reify.Optimize
