module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Ground
public import OAI.NumberTheory.Langlands.FundamentalCurve.Pattern.Envelope

/-!
# Local contact test for graphs

Definition `fc:gates:test` once strict rationality has been stipulated.
We also use this for merely continuous profiles, or even a pattern.
-/

@[expose] public section

noncomputable section

open MeasureTheory
open scoped ENNReal

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Ground

open TimeGroup

variable (G : Ground)

/-- Order required by local contacts, formula `fc:gates:integral`. -/
def D (b : Pattern G.Z) (x y : G.Z) (χ : G.Pt) : ℝ≥0∞ :=
  ENNReal.ofReal (scale x) *
    ∫⁻ d, ENNReal.ofReal (b (x * d / y)) ∂G.contact χ

variable {A : Type*} [Zero A]

/-- Test at a pair of poses for operator `f` of depth `ν`. -/
structure TestsAt (ν : G.Pt → A → EReal) (b : Pattern G.Z) (x y : G.Z) (f : A) : Prop where
  zero : 0 < b (x / y) → f = 0
  depth : ∀ χ, G.D b x y χ ≤ ν χ f

/-- Test for a binary operator. -/
def Tests (ν : G.Pt → A → EReal) (b : Pattern G.Z) (f : G.Z → G.Z → A) : Prop :=
  ∀ x y, G.TestsAt ν b x y (f x y)

/-- Soft test: test some continuous envelope. -/
def Soft (ν : G.Pt → A → EReal) (a : Pattern G.Z) (f : G.Z → G.Z → A) : Prop :=
  ∃ b, a.Envelope b ∧ G.Tests ν b f

variable {G} {ν : G.Pt → A → EReal} {a b : Pattern G.Z} {x y : G.Z}
variable {f : G.Z → G.Z → A}

theorem D_mono (h : ∀ z, a z ≤ b z) (x y : G.Z) (χ : G.Pt) :
    G.D a x y χ ≤ G.D b x y χ :=
  mul_le_mul' le_rfl (lintegral_mono fun _ ↦ ENNReal.ofReal_le_ofReal (h _))

@[simp]
theorem D_zero (x y : G.Z) (χ : G.Pt) : G.D 0 x y χ = 0 := by
  simp [D]

theorem TestsAt.mono {f : A} (hf : G.TestsAt ν b x y f)
    (h : ∀ z, a z ≤ b z) : G.TestsAt ν a x y f where
  zero ha := hf.zero (ha.trans_le (h _))
  depth χ := (EReal.coe_ennreal_le_coe_ennreal_iff.mpr (D_mono h x y χ)).trans (hf.depth χ)

theorem Tests.mono (hf : G.Tests ν b f) (h : ∀ z, a z ≤ b z) : G.Tests ν a f :=
  fun x y ↦ (hf x y).mono h

theorem Tests.soft (hf : G.Tests ν b f) (h : a.Envelope b) : G.Soft ν a f :=
  ⟨_, h, hf⟩

theorem Soft.mono (hf : G.Soft ν b f) (h : a ≤ b) : G.Soft ν a f := by
  obtain ⟨c, hc, hf⟩ := hf
  exact ⟨c,hc.of_le h,hf⟩

theorem Soft.tests (hf : G.Soft ν a f) : G.Tests ν a f := by
  obtain ⟨_, h, hf⟩ := hf
  exact hf.mono h.le.2

end OAI.NumberTheory.Langlands.FundamentalCurve.Ground
