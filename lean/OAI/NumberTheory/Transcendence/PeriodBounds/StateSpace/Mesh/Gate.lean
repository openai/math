module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.FiniteTail

/-!
# Gate cost estimates (claims around *p-adic Schanuel* L11175ff)
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds

open Arena Equiv OAI.NumberTheory.Transcendence.Schanuel.Circuit
namespace ThermalShift

variable {X Q K Y : Type}

/-! ## Gate tests on graded pieces -/

/-- Operate on the quotient together with a fresh register. -/
def sendQ (e : X ≃ Q × K) (p : Perm (Q × Y)) : Perm (X × Y) :=
  let z := zipChart e (allQ Y)
  z.trans ((p.prodCongr (.refl _)).trans z.symm)

/-- Operate on the kernel together with a fresh register. -/
def sendK (e : X ≃ Q × K) (p : Perm (K × Y)) : Perm (X × Y) :=
  let z := zipChart e (allK Y)
  z.trans (((Equiv.refl _).prodCongr p).trans z.symm)

theorem sendQ_apply (e : X ≃ Q × K) (p : Perm (Q × Y)) (a : X × Y) :
    sendQ e p a =
      let b := p ((e a.1).1, a.2)
      (e.symm (b.1,(e a.1).2), b.2) := rfl

theorem sendK_apply (e : X ≃ Q × K) (p : Perm (K × Y)) (a : X × Y) :
    sendK e p a =
      let b := p ((e a.1).2, a.2)
      (e.symm ((e a.1).1,b.1), b.2) := rfl

def firstChart (X : Type) [AddCommGroup X] : X × X ≃ X × X where
  toFun a := (a.1-a.2,a.1)
  invFun a := (a.2,a.2-a.1)
  left_inv a := by simp
  right_inv a := by simp

/-- Displacement estimates on both comparator input and output. -/
def GatePrice [Digit] {ι : Type} {A : Arena} (t : Therm) (B : DigitBand ι)
    (x y : A (Labels B)) (hx hy : Prop) (k : ℤ) (price : ℝ) : Prop :=
  ∀ (R : Type) [Alphabet R] (p : Perm (Labels B × R)),
    (∀ z, ((B.cut (fun _ => k)).split (p z).1).2 = ((B.cut (fun _ => k)).split z.1).2) →
    let cold := A.anchor R t.l
    let v := (x ⊠ y) ⊠ cold
    let both (g : Perm ((Labels B × Labels B) × R)) (w : A (Labels B)) :=
      dist (run p (w ⊠ cold)) (w ⊠ cold) ≤ dist (run g v) v ∧ dist (run g v) v ≤ price
    (hx → both (sendQ (diffChart _) p) (lowOut x y)) ∧
    (hy → both (sendQ (firstChart _) p) (lowOut x y)) ∧
    (hx → hy → both (sendK (firstChart _) p) (highOut x y))

end ThermalShift
/-- Uniform low-tail test estimates and high tails.
Cut strictly below j-i (so to test a digit j-i-1, use i).
Includes kernel-first section identification.
-/
def GateClaim : Prop :=
  ∀ [Digit] (ι : Type) [Finite ι] (w : ℝ) (a : Bond),
    ∃ b : Bond, ∀ (A : Arena) [A.FlagInterpolation] [A.Fold] (t : Therm), t.width ≤ w →
      ∀ (B : DigitBand ι) (j : ℤ) (x y : A (Labels B)),
        Caps t.l t.u x → Caps t.l t.u y →
        ((B.Tails t a .high j x ∨ B.Tails t a .high j y) →
          B.Tails t b .high j (highOut x y)) ∧
        (B.Tails t a .high j x → B.Tails t a .high j y →
          B.Tails t b .high j (lowOut x y)) ∧
        gradeQ (ThermalShift.firstChart _) (x ⊠ y) = lowOut x y ∧
        gradeK (ThermalShift.firstChart _) (x ⊠ y) = highOut x y ∧
        ∀ i, b.delay ≤ i →
          ThermalShift.GatePrice t B x y (B.Tails t a .low j x) (B.Tails t a .low j y)
            (Tail.low.cut j i) (b.fee i)

end OAI.NumberTheory.Transcendence.PeriodBounds
