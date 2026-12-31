module

public import OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw.LowBox.Basic
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.CrossAlignment
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.PrimeSample

/-!
# Cell specifications
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw

open ArithmeticIntersections Arith TimeGroup
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
variable {A : R.Bundle}

open Filter

variable (m : PrimeMotion P G) (γ : ReturnGerm P)

/-- Translation for probing the moving jet. -/
def target (z : TimeGroup G) (n : ℝ) :=
  z * (γ.theta m.sample)⁻¹ * tauBack n

variable (e : LowBox L) (z : TimeGroup G)

/-- Pair of profiles for a localized cell. Low has constant mass.
Its support is thin around the moving target. -/
structure Cell (U : Set (TimeGroup G)) (c : ℝ) where
  high : Profile G
  low : PIndex P → Profile G
  mass : ℝ
  high_fit : high ≤ e.B.profile
  low_fit (i) : low i ≤ (e.C i.2.1).profile
  low_mass (i) : (low i).mass = mass
  mass_nn : 0 ≤ mass
  align (i : PIndex P) : Aligned i.2.1 (m.alpha i.2.1 i.2.2)⁻¹
    (0 - depthLo i.2.1 e.d) high (low i)
  thin : ∀ᶠ i in γ.filter, (low i).Thin U c (target m γ z i.1)

namespace Cell

variable {m γ e z} {U : Set (TimeGroup G)} {c} (C : Cell m γ e z U c)

/-- The high mask lies inside the desired test profile g on port p,
near z in step coordinates. -/
structure Fits (p : Jet.Port L) (g : Profile G) {ι : Type} (x : ι → Input A G) : Prop where
  high : C.high ≤ g
  box : Jet.Port.slot e.B ≤ p
  near (j y) : 0 < C.high y → (x j).val z - e.h ≤ (x j).val y

variable (l : t.Label G) (w : ℝ)

abbrev mask := l.slotK e.B w C.high

abbrev base (A : R.Bundle) := (tLeft A.gen).sub (C.mask l w)

abbrev edge (i : PIndex P) := l.slotK (e.C i.2.1) w (C.low i)

end Cell

end OAI.NumberTheory.Langlands.FundamentalCurve.JetLaw
