module

public import OAI.Probability.Langlands.Amal.Cube
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Purification output
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Amal

open NumberTheory.Langlands

open scoped Ac

open Filter MeasureTheory

instance cubeMeas {E : Type} [Monoid E] {A : Ac.{0}} [Abel A] [Measured A] :
    MeasurableSpace (Cube E A) := borel _

instance {E : Type} [Monoid E] {A : Ac.{0}} [Abel A] [Measured A] :
    BorelSpace (Cube E A) := ⟨rfl⟩

open Alg Slots

variable {Λ κ : Type} {A : Ac.{0}} [Abel A] [Measured A] [Tensor A]
local notation "S" => Slots Λ κ
local notation "K" => Cube S A

/-- The uniform bound `b` survives splitting the operator into two factors;
and recursively so. -/
def Depth (b : K → ℝ) {X : A} : ℕ → Arr S X X → Prop
  | 0, f => ∀ (W : World A) (T : Env S W.B), T.rk W f ≤ b (T.law W) * T.mass
  | n+1, f => ∃ g h, f = g ≫ₐ h ∧ Depth b n g ∧ Depth b n h

theorem Depth.bound {b : K → ℝ} {X : A} {n : ℕ} {f : Arr S X X} (hd : Depth b n f)
    (W : World A) (T : Env S W.B) : T.rk W f ≤ b (T.law W) * T.mass := by
  induction n generalizing f with
  | zero => exact hd W T
  | succ n ih =>
    obtain ⟨g,h,rfl,hg,_⟩ := hd
    exact (T.rk_seq_le_left W _ _).trans (ih hg)

def CleanLaw (z : K) : Prop :=
  ∃ (W : World A) (T : Env S W.B), T.Clean W ∧ T.law W = z

/-- Mixture producing a raw test law as regards asymptotic deep events. -/
structure Spectrum (raw : K) where
  μ : Measure K
  [prob : IsProbabilityMeasure μ]
  full : ∀ᵐ z ∂μ, z ∈ μ.support
  clean : ∀ z ∈ μ.support, CleanLaw z
  lower (t : Test S A) : (∫ z, obs t z ∂μ) ≤ obs t raw
  upper {b : K → ℝ} (hb : Continuous b) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ (t : Test S A), Depth b n t.f →
      obs t raw ≤ (∫ z, b z ∂μ) + ε

attribute [instance] Spectrum.prob

end OAI.Probability.Langlands.Amal
