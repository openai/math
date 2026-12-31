module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Powered
public import OAI.ArithmeticGeometry.Langlands.Pack.Prime

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC

open Analysis.Langlands ArithmeticGeometry.Langlands

open GaloisReciprocity

open Real

variable {K : Sky} {S : Static} {I : Type} [Fintype I]

/-- Contact criterion between label `g` at payload time and label `h` at
sensor time. -/
def Meets (K : Sky) (p : Nat.Primes) (g h : K.G) : Prop :=
  ∃ k, g = h * (k * K.frob p * k⁻¹)

/-- Good palette trial, static part. -/
structure Trial (P : Palette S K.G I) (q : I → Nat.Primes) (T ε B δ : ℝ) : Prop where
  sound : P.Sound B δ
  many : exp (ε * T) ≤ Fintype.card I
  distinct : Function.Injective q
  banded : ∀ i, q i ∈ Pack.band T (T + 1/100)
  good : ∀ p ∈ Pack.band (T - 1) (T + 1), K.good p
  hit : ∀ i g h, Meets K (q i) g h → P.Matches i g h (exp (-(10*T)))
  miss : ∀ i, ∃ bad : Finset Nat.Primes, Pack.mass bad ≤ (Fintype.card I : ℝ)^(-0.9:ℝ) ∧
    ∀ p ∈ Pack.band (T - 1) (T + 1), p ∉ bad →
      ∀ g h, Meets K p g h → P.Misses i g h (exp (-(10*T)))

/-- Scenario to be excluded. -/
def Good (T ε C B δ : ℝ) : Prop :=
  log T ≤ B ∧
  ∃ (K : Sky) (_ : Finite K.G) (S : Static) (F : Surface K S)
    (I : Type) (_ : Fintype I) (P : Palette S K.G I)
    (q : I → Nat.Primes) (E : Engine F P) (τ : ℝ),
    τ ∈ Set.Icc (10*C) B ∧ Powered E C B τ ∧ Trial P q T ε B δ

/-- ASC key proposition: there are no good scenarios in the indicated
asymptotic regime. -/
def Forbid : Prop :=
  ∀ (ι : Type) (U : UFrame ι) (T B δ : ι → ℝ) (ε C η : ℝ),
    Huge (U.cls T) → Subpower (U.cls T) (U.cls B) → 0 < ε → 1 ≤ C → 0 < η →
    ¬ ∀ᶠ i in U.f, δ i ∈ Set.Icc 0 (T i ^ (-η)) ∧ Good (T i) ε C (B i) (δ i)

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC
