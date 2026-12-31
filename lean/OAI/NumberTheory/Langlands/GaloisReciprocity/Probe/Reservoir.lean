module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Spot
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Palette

/-!
# Pressure on a palette

Targeted inequality for the two-color test at a spot, uniform on a
"reservoir" closed under tensor. Thus applicable after taking an
arbitrarily large power of a fixed dial line to achieve small arch slack.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
open GlobalLanglandsGroup

variable (K : Type) [Group K] [TopologicalSpace K] [GalCompact K] [HasLoc K]
  {F : Type} [Field F] [NumberField F] (e : ClosureHom ℚ F)
  {ℓ : ℕ} [Fact ℓ.Prime] (ι : QpBar ℓ ≃+* ℂ)

def Tall (q : Nat.Primes) (l : ℕ) (Y : FRep (QpBar ℓ) (AbsGal F)) : Prop :=
  ∀ v : FinPlace F, v.p = q → ∃ A, (aut K e ι Y).locFin v = Param.sp A (l-1)

def pairScore (X Y : FRep (QpBar ℓ) (AbsGal F)) : ℝ :=
  score (aut K e ι X * (aut K e ι Y).dual) / (X.dim * (Y.dim : ℝ))

variable [PeriodRings]

/-- Conditions for testing four-by-four. -/
structure Tray (q : Nat.Primes) (l : ℕ) (δ : ℝ) (k : ℕ)
    (X Y : FRep (QpBar ℓ) (AbsGal F)) : Prop where
  simple_x : X.Simple
  simple_y : Y.Simple
  short : X.dim ≤ l
  long : Y.dim ≤ l
  tall : Tall K e ι q l Y
  interval τ : ∃ b : ℤ, ∀ a : ℤ, a ∈ X.ht τ ∨ a = 0 ∨ a ∈ Y.ht τ → b-k ≤ a ∧ a ≤ b
  cost_x : rate k false - δ ≤ pairScore K e ι X Y
  cost_one : rate k false - δ ≤ pairScore K e ι 1 Y

/-- A stable reservoir of objects with pressure inequality. -/
structure Reservoir (z : Spot F) (l : ℕ) where
  has : FRep (QpBar ℓ) (AbsGal F) → Prop
  C : ℝ
  T : ℝ
  pos : 0 < C
  cool {X} : has X → Cool ι X
  one : has 1
  tensor {X Y} : has X → has Y → has (X.tensor Y)
  bound {X Y δ k} : has X → has Y → Tray K e ι z.prime l δ k X Y →
    ∀ p : Palette, p.blend (z.geo ι X) = p.ref (z.geo ι Y) →
    ∀ ε : ℝ, 0 < ε →
      -(C * glint ε * p.score (z.spectral K e ι X) (z.spectral K e ι Y)) ≤ δ + T * faint ε

class PalettePressure : Prop where
  supply {F : Type} [Field F] [NumberField F] {e : ClosureHom ℚ F}
    {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} :
    Ground K e ι → (∀ g : fieldMask e, ¬Chord g) →
    ∀ (z : Spot F), z.prime.val ≠ ℓ → Split (fieldMask e) z.prime.val →
    ∀ {l}, 0 < l →
    ∀ {I : Type} [Finite I] {X : I → FRep (QpBar ℓ) (AbsGal F)},
      (∀ i, Cool ι (X i)) → ∃ r : Reservoir K e ι z l, ∀ i, r.has (X i)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
