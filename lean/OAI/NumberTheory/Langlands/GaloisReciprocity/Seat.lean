module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationLabel
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeMotion
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Shape

/-!
# Concrete seat for the surface calculations

P8 §§70–73 (also used in P7). Raw arithmetic of one axis. Here
`Seat` just packages a few pieces of existing data. We work over a
*primal* tape in an arithmetic category, but express cuts of it,
and of its specialization windows, in **emitter** order. We allow
tensoring by arbitrary passive coefficients on the right.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections
open scoped Ac
open OrderDual

/-- Raw data of one tape. -/
structure Seat (R : Arith) (K : Sky) where
  P : PrimePlaces R
  L : ℝ
  t : Tape P L
  l : t.Label K.G
  m : PrimeMotion P K.G

namespace Seat

variable {R : Arith} {K : Sky} (S : Seat R K)

/-- Tape at width `w` with passive coefficient `C`. -/
abbrev ET (C : R.Bundle) (w : ℝ) : R.Bundle := (S.t.T w).tensor C

/-- Its generic emitter cuts. -/
abbrev Ecut (C : R.Bundle) (w : ℝ) := (S.ET C w).Cutᵒᵈ

/-- Tape radix. -/
def radix (C : R.Bundle) (p : Nat.Primes) (v w : ℝ) :
    Mor (S.ET C v).obj (S.ET C w).obj :=
  S.t.radT p v w ▷ₐ C.obj

/-- Its generic fiber (choosing the whiskered form). -/
def radixG (C : R.Bundle) (p : Nat.Primes) (v w : ℝ) :
    Mor (S.ET C v).gen (S.ET C w).gen :=
  S.t.radTG p v w ▷ₐ C.gen

/-- Projection by radix, used for `0 ≤ v ≤ w`. -/
def rad (C : R.Bundle) (p : Nat.Primes) (v w : ℝ) (X : S.Ecut C w) : S.Ecut C v :=
  toDual ((S.radixG C p v w).pull X.ofDual)

/-- Height, in absolute units (when ambient is neutral). -/
def ht (C : R.Bundle) (w : ℝ) (X : S.Ecut C w) : EReal :=
  -(S.ET C w).d X.ofDual

/-- Scalar slot on the tape. -/
def slot (C : R.Bundle) (w : ℝ) (F : Profile K.G) : S.Ecut C w :=
  toDual ((tRight C.gen).sub (S.l.kernel w F))

/-- Static cylinder cut on the tape. -/
def st (C : R.Bundle) (w : ℝ) (X : C.Cutᵒᵈ) : S.Ecut C w :=
  toDual ((tLeft (S.t.T w).gen).sub X.ofDual)

/-- Window `[a,b]` at `p`. In emitter order the prefix of duration `d`
corresponds to the primal quotient window `[b-d,b]`. -/
abbrev win (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ) : R.C :=
  S.P.reduce p a b (S.ET C w).obj

/-- Cuts of a window (in emitter order). -/
abbrev Acut (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ) :=
  (Sb (S.win C w p a b))ᵒᵈ

/-- Specialization. -/
def sp (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (X : S.Ecut C w) : S.Acut C w p a b :=
  toDual (S.P.sp p a b (S.ET C w) X.ofDual)

/-- Aperture (specialization of slot). -/
def aper (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (F : Profile K.G) : S.Acut C w p a b :=
  S.sp C w p a b (S.slot C w F)

/-- Lens of two slots. -/
def lens (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b : ℝ)
    (F G : Profile K.G) : S.Acut C w p a b :=
  S.aper C w p a b F ⊓ S.aper C w p a b G

/-- Radix projection on windows. -/
def radWin (C : R.Bundle) (q : Nat.Primes) (v w : ℝ)
    (p : Nat.Primes) (a b : ℝ) (X : S.Acut C w p a b) : S.Acut C v p a b :=
  toDual (((S.P.reduce p a b).map (S.radix C q v w)).pull X.ofDual)

/-- Emitter prefix embedding (when `b' = b`, `a' ≤ a`) and suffix
projection (when `a' = a`, `b' ≤ b`). -/
def slide (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b a' b' : ℝ)
    (X : S.Acut C w p a b) : S.Acut C w p a' b' :=
  toDual (((S.P.place p).slide a' b' a b _).pull X.ofDual)

/-- Prefix marker of duration `d`. -/
def mark (C : R.Bundle) (w : ℝ) (p : Nat.Primes) (a b d : ℝ) :
    S.Acut C w p a b :=
  S.slide C w p (max a (b - d)) b a b ⊤

end Seat
end OAI.NumberTheory.Langlands.GaloisReciprocity
