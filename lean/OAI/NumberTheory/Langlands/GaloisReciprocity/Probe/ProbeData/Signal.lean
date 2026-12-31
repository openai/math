module

public import OAI.NumberTheory.Langlands.Mask
public import OAI.NumberTheory.Langlands.ParamDefs
public import OAI.NumberTheory.Langlands.GaloisMeasurableSpace
public import OAI.MeasureTheory.Langlands.HaarProb
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Wave
public import Mathlib.MeasureTheory.Integral.Bochner.Basic

/-!
# Two-list correlation signal

Convention: Galois label `a` here is from the *inverse* compact label of
the square construction; so to compare with right-translation correlations,
the move by `k` here corresponds to right-translation by `k⁻¹`. This gives
the same total autocorrelation by reality.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData

open MeasureTheory.Langlands

open scoped ComplexConjugate

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
    (d : ProbeData ι S)

/-- Coefficients on a tensor pair of the two lists. -/
def joint (m : Modulation S) (i : d.I) (j : d.J) (a : S) : ℂ :=
  m.b a * d.x a i * conj (d.y a j)

/-- Correlation of coefficients against left translation. -/
def r (m : Modulation S) (i : d.I) (j : d.J) (g : S) : ℂ :=
  ∫ a, conj (d.joint m i j a) * d.joint m i j (g * a) ∂haarProb S

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
    (P : d.I ⊕ d.J → Param (galMask K S)) (m : Modulation S)

/-- Normalized character of a block. -/
def block (i : d.I ⊕ d.J) (k : galMask K S) : ℂ := (P i).char k / d.size i

/-- Signal on the mask. -/
def HMask (k : galMask K S) : ℝ :=
  (∑ i, ∑ j, d.r m i j (galMask.gal K S k) *
    (d.block P (.inl i) k * conj (d.block P (.inr j) k))).re / S.toSubgroup.index

open scoped Classical in
/-- Signal on the compact group. -/
def H (k : K) : ℝ :=
  if h : k ∈ galMask K S then d.HMask P m ⟨k, h⟩ else 0

variable [MeasurableSpace K] [BorelSpace K]

/-- Conjugacy average. -/
def theta (k : K) : ℝ := ∫ u, d.H P m (u * k * u⁻¹) ∂haarProb K

/-- Centering condition (no trivial component needed). -/
def Centered : Prop := (∫ k, d.H P m k ∂haarProb K) = 0

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.ProbeData
