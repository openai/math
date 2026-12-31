module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Sensor
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.DialGuard

/-!
# Separator decoded interface
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith Link BS
open scoped Ac Reg

variable {R : Arith} [Coherent R] [NeutralTensor R] {T : Press R}
variable {G : Type} [CommGroup G]
variable {U V A B C D : Type} {W X Y Z : Reg R}

def bigDial := (2:ℝ)^2048

/-- Room for localization, long words of scalar digits through size u^1000000. -/
structure Spin.Room (s : Spin) : Prop where
  huge : bigDial ≤ s.u
  few : (s.d:ℝ) ≤ s.u^400
  wide : (s.A:ℝ) = s.u^1000000000
  fine : s.u^1000000000000 ≤ 2^s.k

/-- Fresh word for the short control. -/
abbrev Twin (m : ℕ) := Fin (2^m) × Fin (2^m)

def skew {m} (z : Twin m) : ℤ := (z.1.val : ℤ) - z.2.val

def pingRate (m : ℕ) := 1 / (100 * Real.log (2^m))

namespace Dial

variable (d : Dial T G U W) (x : W.Cut) (p : Leaf T A X)

def swipe (t : A → G) : (X ⊗ᵣ W).Cut :=
  (d.lever p t).iso.hom.push (Sb.tensor ⊤ x)

/-- Cached shift softness. -/
def Calm (i : Ink T) (u : ℝ) :=
  ∀ {B C : Type} [Finite B] [Nonempty B] [Finite C] [Nonempty C]
  {Y} (q : Leaf T B Y) {f : B → C}, Fair f → ∀ (t : C → G) (l),
    let Q := i.scan q f l
    let F := (ind x).scale (1/u^4)
    i.err q f Q ≤ 1/u^10 →
      (Q ⊗ₛ F).d₁ (d.tug F q (fun b => t (f b)) Q) ≤ 1/u^7

end Dial

namespace Dial

variable {m : ℕ} {s : Spin} (d : Dial T (Grid s) U W) (x : W.Cut)
variable (pz : Leaf T (Twin m) Z)
variable (p : Leaf T A X) (k : A → Fin s.d → ℤ)
variable (H : Axes R)

/-- Short gestures. -/
@[implicit_reducible] def sensor : Sensor R s :=
  ⟨_, fun t => d.swipe x pz (fun z => t ^ skew z)⟩

/-- Long tide. -/
def wind (e : ℝ) : ((s.surf (H s.A)).tensor (X ⊗ᵣ W).b).Cut :=
  ⨆ a, ⨆ (w : Fin s.d → ℝ) (_ : ∀ j, 0 ≤ w j) (_ : ∑ j, w j < e),
    (s.tile (H s.A) a w).tensor (d.swipe x p (fun u => key (k u) a))

structure Ready (i : Ink T) (l : Lens) : Prop where
  rational : W.b.Rational x
  calm : d.Calm x i s.u
  short : (d.sensor x pz).Good H l
  small (e : ℝ) : e ≤ 3 / s.u ^ 10 →
    nrk (d.wind x p k H e) ≤ rk x + (1 / s.u ^ 8)
  cheap (e : ℝ) : e ≤ 3 / s.u ^ 10 →
    let E := (s.surf (H s.A)).tensor (X ⊗ᵣ W).b
    ((-3 * E.rank : ℝ) : EReal) ≤ E.d (d.wind x p k H e)

end Dial

/-- Enough decode strength. The spin lower bound can depend on short parameters. -/
def Decodes (H : Axes R) :=
  ∀ m : ℕ, bigDial ≤ m →
   ∃ (l : Lens) (S : ℝ),
   ∀ (s : Spin), s.Room → S ≤ s.u →
    ∀ {T : Press R} (i : Ink T) [i.Good], i.w = pingRate m →
    ∀ {A : Type} {X Z} (pz : Leaf T (Twin m) Z)
      (p : Leaf T A X) (k : A → Fin s.d → ℤ),
      (∀ a j, |(k a j : ℝ)| ≤ s.u^1000000) →
      ∃ (U : Type) (W : Reg R) (d : Dial T (Grid s) U W) (x : W.Cut),
        d.Ready x pz p k H i l
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
