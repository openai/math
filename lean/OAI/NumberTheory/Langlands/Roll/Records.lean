module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.WaveSpec
public import OAI.NumberTheory.Langlands.Reel.Grid
public import OAI.NumberTheory.Langlands.Origins
public import OAI.NumberTheory.Langlands.Reel.Quality

/-!
# Realizing energies in arithmetic
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Roll

open Analysis.Langlands

open ArithmeticIntersections _root_.MeasureTheory _root_.Filter

variable {K : Type} [Group K] [TopologicalSpace K] [GalCompact K] [Stabilizers K]
  (S : Roll K)

/-- The energies agree with each spectral construction agreeing with the
arithmetic displacements outside its omission set and a finite set. Different
arithmetic realizations at different quotients are thus tied together. -/
def Records : Prop :=
  ∀ (q : LieQuotient K) (O : Origins K) {s} {h : Nat.Primes → Measure q.G},
    IsSpectrum s h →
    (∀ᶠ p in cofinite, p ∉ s → ∀ᵐ g ∂h p, IsConj g (q.proj (O.lift p))) →
    ∀ f : Age q.G, modeEnergy s h f.sig = ENNReal.ofReal ((S.score q).Q f)

/-- Records + uniform grid budget. -/
structure Ready : Prop where
  records : S.Records
  budget (C : Reel K) {O ℓ} : C.Realizes O → C.Quality ℓ → C.Budget S

end OAI.NumberTheory.Langlands.Roll
