module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.Harmonic
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard
public import OAI.NumberTheory.Langlands.Base.Coherent
public import Mathlib.NumberTheory.NumberField.DedekindZeta
public import Mathlib.Analysis.Meromorphic.Order
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.SpectralPackage
import OAI.NumberTheory.Langlands.HeckeLFunctions.DedekindZeros
import OAI.NumberTheory.Langlands.HeckeUnitary
import OAI.NumberTheory.Langlands.ClosureHom.Factor

/-!
# Counting a Dedekind zero

Convenience specialization of the spectral theorem to trivial character.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open HeckeLFunctions

open scoped ED.Standard

/-- Spectral multiplicity for Dedekind zeta.

Here `f` is the meromorphic continuation and `S` is the eigenspace. -/
theorem dedekindCount {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (F : Type) [Field F] [NumberField F] (j : F →ₐ[ℚ] AlgClosure ℚ) :
    ∃ f : ℂ → ℂ,
      Meromorphic f ∧
      (∀ s : ℂ, 1 < s.re → f s = NumberField.dedekindZeta F s) ∧
      AnalyticOnNhd ℂ f {1}ᶜ ∧
      (∀ s : ℂ, 0 < s.re → s.re < 1 → f s = 0 → s.re = 1 / 2) ∧
      ∀ t : ℝ, ∃ S : Submodule ℂ T.harmonic,
        (∀ v, v ∈ S ↔ ∀ (x : ℝ) (k : T.K),
          (∀ a : F, GalCompact.gal T.K k (j a) = j a) →
          T.harmonic.ρ (Multiplicative.ofAdd x, k) v =
            Complex.exp (Complex.I * (-t : ℝ) * x) • v) ∧
        FiniteDimensional ℂ S ∧
        meromorphicOrderAt f (1 / 2 + Complex.I * t) = (Module.finrank ℂ S : ℤ) := by
  -- Position F.
  let i := ClosureHom.ofEmb (algebraMap ℚ F) j.toRingHom j.commutes
  have hfix (k : T.K) : k ∈ KF T.K i ↔ ∀ a : F, GalCompact.gal T.K k (j a) = j a := by
    have he : i.emb i.finite = j.toRingHom := ClosureHom.ofEmb_emb ..
    rw [mem_KF]
    exact (i.mem_range_iff i.finite).trans (by rw [he]; rfl)
  -- Trivial character in the actual spectral package.
  let := HaveHarmonic.proved
  have h := (T.spectralPackage.field i).hecke 1 ContinuousMonoidHom.IsUnitary.one
  refine ⟨(zeta F).L, (zeta F).L.meromorphic,
    fun _ => zeta.L_eq_dedekindZeta h.continuation, zeta.analytic h.toAnalyticLaw,
    fun _ => h.zeros, fun t => ⟨_, ?_, h.finite t, ?_⟩⟩
  · intro v
    refine (HeckeChar.mem_zeta_eigenspace _ i t v).trans ⟨?_, ?_⟩
    · intro hv x k hk
      exact hv (Multiplicative.ofAdd x, ⟨k, (hfix k).2 hk⟩)
    · intro hv z
      exact hv z.1.toAdd z.2 ((hfix _).1 z.2.property)
  · exact (MerUnits.meromorphicOrderAt_eq ..).trans
      (congrArg (fun n : ℤ => (n : WithTop ℤ)) (h.central t))

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
