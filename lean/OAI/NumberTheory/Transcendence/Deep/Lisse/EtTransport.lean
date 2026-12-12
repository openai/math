module

public import OAI.NumberTheory.Transcendence.Deep.Lisse.BaseTransport
public import OAI.NumberTheory.Transcendence.Deep.Lisse.FlagData
public import OAI.NumberTheory.Transcendence.Deep.Relative.Point
public import OAI.NumberTheory.Transcendence.Deep.Gauss.Decay
public import OAI.NumberTheory.Transcendence.Deep.Artin.BET
public import OAI.NumberTheory.Transcendence.MumfordTate.F.GoodLevels
public import OAI.NumberTheory.Transcendence.MumfordTate.M.Prepared
public import OAI.NumberTheory.Transcendence.MumfordTate.M.MarkGaussET

/-!
# Transport, finite levels and marked packets

Interface producing arithmetic paths, representation, bases and covers on the
measuring line from a Betti preparation. The final statement isolates the
part of flag stability contributed by the stability at the archimedean and
base-Galois generators.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.MeasureET
open MumfordTate.M MumfordTate.L Betti Curves Deep Matrix Filter
open AlgebraicGeometry

variable (S : Setup)
  {K : TraceKit S.base.line S.a}
  (T : BaseTransport S.toStage S.indices K)

/-- Transport extends analytic continuation in the comparison bases. -/
structure ArchComp [StiffGeometry] : Prop where
  basis_start (hx : algebraMap qbar ℂ K.base.x = (S.base.anchor : ℂ))
      (p : ℕ) [Fact p.Prime] (i) :
    T.basis p K.start i =
      (S.atPt _).BET (Sp.pt (algebraMap qbar ℂ)) p S.r
        (S.atBasis _ _ hx (.refl _) i)
  basis_walk (y : TracePt S.base.line) (s : y.Ω →+* ℂ)
      {z : S.base.plane} (hx : s y.x = (z : ℂ))
      (γ : πpath S.base.anchor z) :
    ∃ g : K.Arrow y,
      (∀ t, s (K.inc g t) = algebraMap qbar ℂ t) ∧
      ∀ (p : ℕ) [Fact p.Prime] (i), T.basis p g i =
        (S.atPt _).BET (Sp.pt s) p S.r (S.atBasis _ _ hx γ i)

variable (p : Nat.Primes)
attribute [local instance] Stage.gaussFact

/-- Marked covers extracted from the flag. -/
structure Enclosure (D : FlagData S.P K T.rhoC)
    {A : Periods S.base S.indices} {s : ℂ} {η : S.indices → PowerSeries ℚ}
    (H : S.P.Complete A s η) : Prop where
  levels : AllLevels H.core D.rho
  good : ∀ᶠ q : Nat.Primes in cofinite, MumfordTate.F.GoodLevels H.core D.rho q.val
  packets (M : Beacon.Model S.beacon p) :
    (D.rep H).HasPackets (p := p.val) (y := .gauss _ p.val)
      (fun s => algebraMap (PX.K p.val) (PX.C p.val) (PX.eval p.val s))
      (PX.Decays p.val) (fun g => readVec (T.coord p.val g (S.gaussET M)))

/-- Arithmetic transport on a prepared setup, and extraction of marked covers
if the Galois action at the anchor respects the flag. -/
def EtTransport : Prop :=
  ∀ [StiffGeometry] (S : Setup) (_ : S.Prepared)
    (p : Nat.Primes) (_ : S.Fortified p)
    {A : Periods S.base S.indices} {s : ℂ} {η : S.indices → PowerSeries ℚ}
    (H : S.P.Complete A s η),
    ∃ (K : TraceKit S.base.line S.a) (T : BaseTransport S.toStage S.indices K),
      ArchComp S T ∧
      ((∀ σ, IsFlag (T.rhoC (K.sectionGal σ)).val) →
        ∃ D : FlagData S.P K T.rhoC, Enclosure S T p D H)

end OAI.NumberTheory.Transcendence.MeasureET
