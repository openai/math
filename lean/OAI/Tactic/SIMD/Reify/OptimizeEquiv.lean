module

public import OAI.Tactic.SIMD.Term

/-!
Term equivalence and congruence lemmas for the optimizer.
-/

public section

namespace OAI.Tactic.SIMD.Reify.Optimize

variable {Var Lut : Nat → Type}
local notation "T" => Tm Var Lut

/-- Semantic equivalence (allowing the two widths to be spelled differently,
e.g. with different parenthesizations; used with equal widths). -/
structure Same {u v} (x : T u) (y : T v) : Prop where
  val (vars : ∀ {w}, Var w → BitVec w) (luts : ∀ {w}, Lut w → Nat → BitVec w) :
    (x.eval vars luts).toNat = (y.eval vars luts).toNat

theorem Same.eq {u} {x y : T u} (h : Same x y)
    (vars : ∀ {w}, Var w → BitVec w) (luts : ∀ {w}, Lut w → Nat → BitVec w) :
    x.eval vars luts = y.eval vars luts :=
  BitVec.toNat_inj.mp (h.val vars luts)

theorem same {u} {x y : T u}
    (h : ∀ vars luts, x.eval vars luts = y.eval vars luts) : Same x y :=
  ⟨fun vars luts => BitVec.toNat_inj.mpr (h vars luts)⟩

theorem refl (w) (x : T w) : Same x x := ⟨fun _ _ => rfl⟩

theorem trans (w) (x y z : T w) (h : Same x y) (i : Same y z) : Same x z :=
  ⟨fun v l => (h.val v l).trans (i.val v l)⟩

theorem nil (x : T 0) : Same (.lit 0 0) x := same fun _ _ => Subsingleton.elim ..

/-! Congruence lemmas. Arguments first follow `Node.head` order after Var Lut,
then new children, old children, proofs. -/

namespace Congr

theorem lookup (w k) (l : Lut w) (x x' : T k) (h : Same x x') :
    Same (.lookup l x) (.lookup l x') := same fun _ _ => by rw [Tm.eval, Tm.eval, h.eq]

theorem extract (w s n) (x x' : T w) (h : Same x x') :
    Same (.extract s n x) (.extract s n x') := same fun _ _ => by rw [Tm.eval, Tm.eval, h.eq]

theorem not (w) (x x' : T w) (h : Same x x') :
    Same (.not x) (.not x') := same fun _ _ => by rw [Tm.eval, Tm.eval, h.eq]

theorem mux (w) (c : T 1) (x y : T w) (c' : T 1) (x' y' : T w)
    (h : Same c c') (i : Same x x') (j : Same y y') :
    Same (.mux c x y) (.mux c' x' y') := same fun _ _ => by rw [Tm.eval, Tm.eval, h.eq, i.eq, j.eq]

local macro "bin" h:ident i:ident : term =>
  `(same fun _ _ => by rw [Tm.eval, Tm.eval, Same.eq $h, Same.eq $i])

section
variable (w : Nat) (x y x' y' : Tm Var Lut w) (h : Same x x') (i : Same y y')
include h i

theorem and : Same (.and x y) (.and x' y') := bin h i
theorem or : Same (.or x y) (.or x' y') := bin h i
theorem xor : Same (.xor x y) (.xor x' y') := bin h i
theorem eq : Same (.eq x y) (.eq x' y') := bin h i
theorem ult : Same (.ult x y) (.ult x' y') := bin h i
theorem add : Same (.add x y) (.add x' y') := bin h i
theorem sub : Same (.sub x y) (.sub x' y') := bin h i
theorem mul : Same (.mul x y) (.mul x' y') := bin h i
theorem udiv : Same (.udiv x y) (.udiv x' y') := bin h i
theorem umod : Same (.umod x y) (.umod x' y') := bin h i

end

variable (w k : Nat) (x : Tm Var Lut w) (y : Tm Var Lut k)
  (x' : Tm Var Lut w) (y' : Tm Var Lut k) (h : Same x x') (i : Same y y')
include h i

theorem app : Same (.app x y) (.app x' y') := bin h i
theorem shl : Same (.shl x y) (.shl x' y') := bin h i
theorem lshr : Same (.lshr x y) (.lshr x' y') := bin h i

end Congr

end OAI.Tactic.SIMD.Reify.Optimize
