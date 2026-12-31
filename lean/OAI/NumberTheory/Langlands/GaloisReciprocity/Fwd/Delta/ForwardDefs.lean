module

public import OAI.NumberTheory.Langlands.RankedBasic
public import Mathlib.Order.Filter.Ultrafilter.Basic

/-!
# Positive probe capacity

Paper 8, related to packet A3 (sections), also A2. This file: definitions.

We simplify the sections constructions, replacing them with a polymatroid.
Intuition: Probe by a thin high slot, forming a capacity on high tests (subobjects
there) and low fixed cuts. Use its "mutual information" between a high test
and low cut: a **supermodular** degree on low cuts that pays for any
specialized overlap.

Constructions below built for a generic lattice of cuts and "tariffs"
(costs). We'll use price = rank + normalized arithmetic height.
-/

@[expose] public section

noncomputable section

open Filter

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta

variable {ι L : Type*}

/-- Price on a class of admissible cuts. -/
structure Tariff (L : Type*) where
  adm : L → Prop
  price : L → ℝ

/-- Asymptotic tariff data, with scale `mass` of the probes ("high tests"). -/
structure Schedule (ι L : Type*) where
  tariff : ι → Tariff L
  ultra : Ultrafilter ι
  mass : ι → ℝ

variable [Lattice L] [Ranked L]

/-- Payment envelope: pay for a cut by a cover, with Lipschitz relaxation
for directional gap. Use with `t ≥ 1`. -/
def Tariff.pay (c : Tariff L) (t : ℝ) (x : L) : ℝ :=
  ⨅ y : {y // c.adm y}, c.price y + t * gap x y

namespace Schedule

variable (s : Schedule ι L)

def rate (M : ℝ) (i : ι) : ℝ := max 1 (M / s.mass i)

def paid (x : ι → L) (M : ℝ) (i : ι) : ℝ :=
  (s.tariff i).pay (s.rate M i) (x i)


/-- Asymptotic capacity: first take a limit at fixed Lipschitz rate
(relative to probe scale), then send the rate to infinity. -/
def cap (x : ι → L) : ℝ :=
  ⨆ M : ℝ, limUnder (s.ultra : Filter ι) (s.paid x M)

/-- Information between test and low cut. -/
def delta (x : ι → L) (v : L) : ℝ :=
  s.cap x + rk v - s.cap (fun i => x i ⊔ v)

/-- Cheapness up to approximations with rank error small relative to probe. -/
def Cheap (x : ι → L) (b : ℝ) : Prop :=
  ∀ ε > 0, ∀ᶠ i in (s.ultra : Filter ι), ∃ y,
    (s.tariff i).adm y ∧ rdist (x i) y ≤ ε * s.mass i ∧ (s.tariff i).price y ≤ b + ε

end Schedule
end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Delta
