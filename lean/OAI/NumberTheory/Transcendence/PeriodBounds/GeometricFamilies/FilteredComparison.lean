module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.AnalyticCoordinates
public import OAI.NumberTheory.Transcendence.PeriodBounds.MarkedSystems.Localization
public import OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies.Cohomology
import Mathlib.RingTheory.Etale.Field
import Mathlib.RingTheory.Smooth.StandardSmoothCotangent

/-!
# Filtered connection: comparison

Claim focusing on panel coordinates. Also frame and base coordinate
availability for interpreting the de Rham connection.
Uses and adapts the project throughout.
-/

public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies

open AlgebraicGeometry Module MarkedSystems
open GeometricPeriods (Tin)

/-- Soundness of geometric comparison data, *Arithmetic estimates* §8 (as in `GriffithsVariation`). -/
@[expose] def FilteredConnectionAgreement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime]
    {H : Hall} {X : Cell (SchFT H.A)} {i : ℤ} (_ : Compatible X)
    {n : Type} [DecidableEq n] [Fintype n]
    {m : Marking H n X i} {d : Basis n H.A (X.HN i)}
    {P : Panel p H n}, m.DefinesPeriodFrame d P → P.Sound

variable {H : Hall}

/-- Adapted from the proof of `etch` in GeometricPeriods.GermGeometry.SpatialRestriction. (That result is for
courses through a mark rather than a principal chart sending anchor mark there;
SpatialRestriction non-TR.) See there for how one can make a course choice too. -/
lemma oriel_etched [Tin] (s : H.Mark) :
    PrincipalChart H s (fun {J} _ => ∃ (ι : Type) (_ : Fintype ι) (t : ι → J.A), Etched t) := by
  have : Algebra.FormallyEtale ℚ H.E := .of_isSeparable ..
  have : Algebra.FinitePresentation ℚ H.E :=
    Algebra.FinitePresentation.of_finiteType.mp inferInstance
  have : Algebra.Etale ℚ H.E := .mk
  have : Algebra.Smooth ℚ H.A := .comp ℚ H.E H.A
  have : (RingHom.ker (H.eval s)).IsPrime := RingHom.ker_isPrime _
  obtain ⟨r,ne,std⟩ :=
    Algebra.IsSmoothAt.exists_notMem_isStandardSmooth ℚ (RingHom.ker (H.eval s))
  apply (PrincipalChart.inlet r ne).mono
  intro J f _ _ j
  let := f.ψ.toAlgebra
  have := j.away
  let g : Localization.Away r ≃ₐ[H.A] J.A := Localization.algEquiv _ _
  have : Algebra.IsStandardSmooth ℚ J.A := .of_algEquiv (g.restrictScalars ℚ)
  obtain ⟨_,_,_,_,⟨p⟩⟩ := Algebra.IsStandardSmooth.out (R := ℚ) (S := J.A)
  exact ⟨_, Fintype.ofFinite _, _, p.basisKaehler, p.basisKaehler_apply⟩

/-- Zariski locally (even around each given mark): simultaneously
find base coordinates, and, given Betti markings on finitely many
cohomology bundles as here, find de Rham frames in their indexing. -/
theorem oriel_frames [Tin] [CohomologyFiberLaws]
    {a : Type} [Fintype a] {n : a → Type} [∀ k, Fintype (n k)]
    {X : a → Cell (SchFT H.A)} {i : a → ℤ}
    (h : ∀ k, Compatible (X k))
    (m : ∀ k, Marking H (n k) (X k) (i k))
    (s : H.Mark) :
    PrincipalChart H s (fun {J} f =>
      (∃ (ι : Type) (_ : Fintype ι) (t : ι → J.A), Etched t) ∧
      ∀ k {Y : Cell (SchFT J.A)} (u : Cell.Along Y (X k) (Sp.map f.ψ)),
        u.IsCart → Nonempty (Basis (n k) J.A (Y.HN (i k)))) := by
  choose r ne basis using fun k => ((h k).bundle (i k)).local_basis (H.eval s) ((m k).b s)
  have nz : H.eval s (∏ k, r k) ≠ 0 := by
    rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun k _ => ne k
  apply (PrincipalChart.inlet _ nz).bind
  intro J f _ _ hf
  rw [← oriel_zero]
  apply (oriel_etched J.zero).mono
  refine fun g _ _ et => ⟨et, fun k _ _ c => basis k c ?_⟩
  apply IsUnit.map g.ψ
  exact isUnit_of_dvd_unit (map_dvd f.ψ (Finset.dvd_prod_of_mem _ (Finset.mem_univ k))) hf.unit

end OAI.NumberTheory.Transcendence.PeriodBounds.GeometricFamilies
