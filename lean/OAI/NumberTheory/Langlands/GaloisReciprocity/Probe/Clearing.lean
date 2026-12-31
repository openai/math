module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Comparison
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Port
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Probe.Tally

/-!
# Clearing finite costs: comparison after cancellations (cut)

The arch spectral cost is the remaining obstacle, apart from a single
marked-prime Euler term and tax in the targeted case.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Probe

/-- Euler slot multiplier (doubled). -/
def weight (p : Pulse) (q : Nat.Primes) (j : ℕ) : ℝ :=
  2 * Real.log q.val * Real.exp (-delay q j / 2) * (p.corr (delay q j)).re

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K]
  [MeasurableSpace K] [BorelSpace K]

namespace ProbeData
variable {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
  {S : OpenSubgroup (AbsGal ℚ)} (d : ProbeData ι S)
  (P : d.I ⊕ d.J → Param (galMask K S))

/-- Uniform floor on normalized doubled arch spectral cost. -/
def Floor (D : Param K → EulerData ℚ) (p : Pulse) (b : ℝ) : Prop :=
  ∀ (m : Modulation S), m.Basic → m.toPulse = p →
    ∀ (I : Type) [Fintype I] (Q : I → Param K) (a : I → ℝ),
      (∀ k, (d.theta P m k : ℂ) = ∑ i, a i * (Q i).char k) →
      m.mass * b ≤ S.toSubgroup.index *
        (∑ i, a i * (2 * tally (D (Q i)).shifts p.arch))

/-- Valid testbed ready for pricing. -/
structure Ready [Stabilizers K] [PeriodRings] : Prop extends d.Valid where
  fittable : d.Fittable
  matches' (i) : Reel.Matched ι 0 (d.V i) (P i)

end ProbeData

/-- Clearance result for a given probe. -/
structure Clear {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ}
    {S : OpenSubgroup (AbsGal ℚ)}
    (L : ∀ q, Port K q) (d : ProbeData ι S) (P : d.I ⊕ d.J → Param (galMask K S))
    (p : Pulse) (b : ℝ) : Prop where
  plain : b ≤ p.archRate d.k d.sharp
  marked {q : Nat.Primes} {t : Target S q} {z} :
    d.Viable t → d.Shape P (L q) t z → ∀ ε : ℝ, 0 < ε →
      b ≤ p.archRate d.k d.sharp +
        (Real.log q.val * faint ε * q.val^t.n) * p.energy +
        weight p q t.n * (glint ε * (L q).gain t * d.flash t z)

class Clearing [Stabilizers K] [PeriodRings]
    (D : Param K → EulerData ℚ) (L : ∀ q, Port K q) : Prop where
  clear {ℓ : ℕ} [Fact ℓ.Prime] {ι : QpBar ℓ ≃+* ℂ} {S : OpenSubgroup (AbsGal ℚ)}
      {d : ProbeData ι S} {P : d.I ⊕ d.J → Param (galMask K S)} :
    d.Ready P → ∀ {p : Pulse}, p.Basic → ∀ {b}, d.Floor P D p b →
    Clear L d P p b

end OAI.NumberTheory.Langlands.GaloisReciprocity.Probe
