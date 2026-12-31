module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import OAI.NumberTheory.Langlands.LatticeModifications.BoxesMix
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Spectrum
public import OAI.NumberTheory.Langlands.LatticeModifications.Lucent.Chart

/-!
# Infinitesimal slit certificate

The widths are positive multipliers at each outer year. The actual
slit need not be at fixed chart coordinates, e.g. to approach a boundary;
the certificate describes the spectrum at the intended limit parameters.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lucent

open Filter Crystal MeasureTheory

universe u
variable {T : Type} {W : UFrame T}

structure Zoom (W : UFrame T) where
  ε : T → ℝ
  pos (i) : 0 < ε i

namespace Zoom
variable (Z : Zoom W) {I : Type u} {U : UFrame I}
  (a : Sound U)

abbrev meter := Sound.lens (Fuses.prod W U) (fun _ => a) Z.pos

abbrev mix : Sound.Mix (Fuses.prod W U) (fun _ => a) (Z.meter a) :=
  Sound.lensMix _ _ Z.pos

variable {C : I → Ac.{0}} [∀ i, Abel (C i)] [∀ i, Tau (C i)] [∀ i, Measured (C i)]
  [Serre.Available.{u}] (X : ∀ i, C i)

abbrev shutter := (Z.meter a).shutter (fun p => X p.2)
abbrev base := (Z.meter a).base (fun p => X p.2)

abbrev see (x : T → a.Pic X) : Sb (Z.base a X) :=
  (Z.mix a).blend (X := fun _ => X) (fun i => (x i).val)

variable {a X} {ι : Type} [Fintype ι]

def test (d : (ι → ℝ) → ℝ → a.Pic X)
    (y : T → ι → ℝ) (b : T → ℝ) (u : ι → ℝ) (h : ℝ) :=
  Z.see a X (fun i => d (y i + Z.ε i • u) (b i + Z.ε i * h))

variable {F : Type} [Preorder F]

/--
Certificate at (z,B). Exact uniform spectrum in every score layer.
Strict inclusions on the chart itself are supplied separately via ClearChart.
-/
structure Slit (D : Chart ι F (a.Pic X)) (δ : F → ℝ) (c : ℝ)
    (z : ι → ℝ) (B : ℝ) (y : T → ι → ℝ) (b : T → ℝ) where
  spec : F → Spectrum (Z.shutter a X) ι
  test (s u h) : Z.test (D s) y b u h = (spec s).plane u h
  uniform (s) : (spec s).μ =
    ENNReal.ofReal (δ s * c) • volume.restrict (simplex z B)
  mask_antitone {s t} : s ≤ t → ∀ {r}, MeasurableSet r → (spec t).mask r ≤ (spec s).mask r

structure Wide (K : Set (ι → ℝ)) (y : T → ι → ℝ) (b : T → ℝ) : Prop where
  feasible (u h) : ∀ᶠ i in W.f,
    y i + Z.ε i • u ∈ K ∧ 0 < b i + Z.ε i * h
  bounded : ∃ H, ∀ᶠ i in W.f, b i ≤ H
  slim : Tendsto Z.ε W.f (nhds 0)

end Zoom
end OAI.NumberTheory.Langlands.LatticeModifications.Lucent
