module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Decode
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Mixer
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Survival

/-!
# Score-level decoder
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

open MeasureTheory

/-- Usually difference of survivals, nonnegative with controlled total. -/
def Allowance (a : ℝ) (P : ℝ → ℝ → Prop) :=
  ∃ j : ℝ → ℝ, (∀ t, 0 ≤ j t) ∧ Integrable j ∧ (∫ t, j t) ≤ a ∧
    ∀ t, -1 ≤ t → P t (j t)

namespace Dial
variable (d : Dial T G U W) (F : BS W) (p : Leaf T A X)

/-- Sensitivity. -/
def throb (t : A → G) := ((0 : BS X) ⊗ₛ F).d₁ (d.tug F p t 0)

/-- Cached shift softness, prior to trim. -/
def Air (i : Ink T) (ε : ℝ) :=
  ∀ {B C : Type} [Finite B] [Nonempty B] [Finite C] [Nonempty C]
  {Y} (q : Leaf T B Y) {f : B → C}, Fair f → ∀ (t : C → G) (l),
    let Q := i.scan q f l
    (Q ⊗ₛ F).d₁ (d.tug F q (fun b => t (f b)) Q) ≤ ε + 2 * i.err q f Q
end Dial

/-- Package a rank bound with the credit. -/
def CoverBill (E : R.Bundle) (a : ℝ) (x : E.Cut) :=
  nrk x ≤ a ∧ Credit E (-3) x

def skewTo {m} (t : G) : Twin m → G := fun z => t ^ skew z

namespace Dial

variable {m : ℕ} {s : Spin} (d : Dial T (Grid s) U W) (F : BS W)
variable (pz : Leaf T (Twin m) Z)
variable (p : Leaf T A X) (k : A → Fin s.d → ℤ)
variable (H : Axes R)

structure Chorus (i : Ink T) (l : Lens) : Prop where
  cap : F.Capped 1
  credit t : -1 ≤ t → Credit W.b (-3) (F.s.ge t)
  air : d.Air F i (1/s.u^10)
  pulse : ∃ t, 0.004 ≤ d.throb F pz (skewTo t)
  low t : -1 ≤ t → ∀ g, Credit (Z ⊗ᵣ W).b (-3) ((d.sensor (F.s.ge t) pz).x g)
  short : Allowance 0.0001 fun t a =>
    CoverBill ((H l.f).E.tensor (Z ⊗ᵣ W).b) (F.sur t + a)
      ((d.sensor (F.s.ge t) pz).pool H l)
  long : Allowance (10/s.u^9) fun t a =>
    ∀ e, e ≤ 3/s.u^10 →
      CoverBill ((s.surf (H s.A)).tensor (X ⊗ᵣ W).b) (F.sur t + a)
        (d.wind (F.s.ge t) p k H e)
end Dial
def Sings (H : Axes R) :=
  ∀ m : ℕ, bigDial ≤ m →
   ∃ (l : Lens) (S : ℝ), l.gap ≤ 0.0005 ∧
   ∀ (s : Spin), s.Room → S ≤ s.u →
    ∀ {T : Press R} (i : Ink T) [i.Good], i.w = pingRate m →
    ∀ {A : Type} {X Z} (pz : Leaf T (Twin m) Z)
      (p : Leaf T A X) (k : A → Fin s.d → ℤ),
      (∀ a j, |(k a j : ℝ)| ≤ s.u^1000000) →
      ∃ (U : Type) (W : Reg R) (d : Dial T (Grid s) U W) (F : BS W),
        d.Chorus F pz p k H i l

end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
