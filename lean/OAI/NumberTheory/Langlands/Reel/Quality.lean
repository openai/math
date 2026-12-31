module

public import OAI.NumberTheory.Langlands.Reel.Basic
public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.ImagSplit

/-!
# Quality conditions on a reel

Numerical conditions given once and for all independently of word width.
In `mean` test at the fixed base quotient only. This saves uniformity in
the compact prime number theorem. `sharp` sees only splitting in a single
number field.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Reel

open MeasureTheory.Langlands

open Filter _root_.MeasureTheory
open scoped Topology

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  (C : Reel K)

/-- Split-prime norms. -/
def primes : PNT.Size C.split where
  q p := p.val.val
  two_le p := p.val.prop.two_le
  finite n := (PNT.primes.finite n).preimage Subtype.val_injective.injOn

/-- Mean over conjugates of the Frobenius label. -/
def classMean (f : C.base.G → ℝ) (p : Nat.Primes) :=
  ∫ l, f (l * C.phiBase p * l⁻¹) ∂haarProb C.base.G

/-- Numerical quality conditions. -/
structure Quality (ℓ : Nat.Primes) : Prop where
  hue : ImagQuad C.hue
  cofinite : C.goodᶜ.Finite
  excluded : ℓ ∉ C.good
  initial (k) : C.F 0 ≤ C.F k
  primary (k) : ∃ d : ℕ, (C.F k).d = (C.F 0).d * ℓ.val ^ d
  growth : ∃ c : ℝ, ∀ k, Real.log (C.F k).d ≤ c * (1 + k)
  sharp : PNT.HasSharpPNT C.primes (fun _ => (1 : ℝ)) (1 / C.mask.d)
  mean (f : C.base.G → ℝ) (hf : Continuous f) (hz : ∀ l, C.paint l ≠ 1 → f l = 0) :
    Tendsto (fun u => Real.exp (-u) * C.primes.theta (fun p => C.classMean f p) (Real.exp u))
      atTop (𝓝 (∫ l, f l ∂haarProb C.base.G))

end OAI.NumberTheory.Langlands.Reel
