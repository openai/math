module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Choir
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Loop.RingBit

/-!
# Inputs for sensitivity
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Compatible R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}
variable {s : Spin} {H : Axes R}
open ArithmeticIntersections.Toric (DyadRoot)
variable {k : ℕ}

abbrev stampLoop (T : Press R) (n : ℕ) := T.leaf (Loop n)
abbrev stampPair (T : Press R) (n : ℕ) := T.leaf Bool ⊗ₚ stampLoop T n
abbrev drumLoop (T : Press R) (n : ℕ) := Dial.rotator (stampLoop T n)

structure Coil (u : Inlet H k) (C : Type) where
  pen : Pen
  label : u.I → DyadRoot → C

namespace Coil
variable {u : Inlet H k} [Finite C] [Nonempty C] (c : Coil u C) (i : Ink T)

def sound (n : ℕ) (j : u.I) :=
  i.scan (stampLoop T n) (fun x => c.label j x.1) c.pen

def beat {n} (z : Loop (n+1)) (j : u.I) :=
  i.scan (stampPair T n) (fun p => c.label j (z.bit p).1) c.pen

def throb (p : Leaf T A X) (n : ℕ) (t : A → Loop n) :=
  (drumLoop T n).throb (u.mixer.put (c.sound i n)) p t
end Coil

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
