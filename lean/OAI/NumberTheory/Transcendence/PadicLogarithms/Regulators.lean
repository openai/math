module

public import OAI.NumberTheory.Transcendence.PadicLogarithms.Spec.GrossKuzmin
public import Mathlib.Algebra.FiniteSupport.Basic
import OAI.NumberTheory.Transcendence.PadicLogarithms.Consequences.GrossKuzmin

/-! # Local norm logarithms in the regulator -/

noncomputable section

namespace OAI.NumberTheory.Transcendence.PadicLogarithms

open NumberField Arith

attribute [local instance 2000] Valued.completable AddCommGroup.toAddCommMonoid

/-- The finite primes of a number field over a given rational prime. -/
public abbrev PrimeAbove (F : Type) [Field F] [NumberField F] (p : ℕ) :=
  {v : IsDedekindDomain.HeightOneSpectrum (𝓞 F) // (p : 𝓞 F) ∈ v.asIdeal}

/-- The sum of the normalized logarithms over embeddings inducing a place above p. -/
@[expose] public noncomputable def embeddingLogSum {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PrimeAbove F p) (u : F) : ℂ_[p] := by
  classical
  exact ∑ᶠ σ : F →+* ℂ_[p],
    if ∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal then
      PadicComplex.log (σ u)
    else 0

/-- The logarithm of the local norm, recovered as a value in ℚ_[p]. -/
@[expose] public noncomputable def localNormLog {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (u : F) (v : PrimeAbove F p) : ℚ_[p] :=
  Classical.epsilon fun x => algebraMap ℚ_[p] ℂ_[p] x = embeddingLogSum v u

private def primeAboveEquiv (F : Type) [Field F] [NumberField F]
    (p : ℕ) [Fact p.Prime] : PPlace F p ≃ PrimeAbove F p :=
  Equiv.subtypeEquivRight fun v => (v.prime_mem_iff p (Fact.out : p.Prime)).symm

private theorem inducesPlace_iff {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (v : PPlace F p) (σ : F →+* ℂ_[p]) :
    (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ v.val.asIdeal) ↔ PPlace.ofHom p σ = v := by
  have hs (a : 𝓞 F) : ‖σ (a : F)‖ < 1 ↔ a ∈ (PPlace.ofHom p σ).val.asIdeal := by
    rw [← PPlace.abv_ofHom p σ, FinPlace.abv_lt_one_iff]
  constructor
  · intro h
    apply Subtype.ext
    apply IsDedekindDomain.HeightOneSpectrum.ext
    ext a
    exact (hs a).symm.trans (h a)
  · rintro rfl
    exact hs

private theorem localNormLog_eq {F : Type} [Field F] [NumberField F]
    {p : ℕ} [Fact p.Prime] (u : F) (v : PPlace F p) :
    localNormLog u (primeAboveEquiv F p v) = normLog p u v := by
  classical
  have h : algebraMap ℚ_[p] ℂ_[p] (normLog p u v) =
      embeddingLogSum (primeAboveEquiv F p v) u := by
    rw [NormLog.sum_fiber, embeddingLogSum, finsum_eq_sum_of_fintype]
    have hcondition (σ : F →+* ℂ_[p]) :
        (∀ a : 𝓞 F, ‖σ (a : F)‖ < 1 ↔ a ∈ (primeAboveEquiv F p v).val.asIdeal) ↔
          PPlace.ofHom p σ = v := inducesPlace_iff v σ
    simp_rw [hcondition]
    rw [← Finset.sum_filter]
    simpa only [Finset.subtype_univ] using
      (Finset.sum_subtype_eq_sum_filter (s := Finset.univ)
        (p := fun σ : F →+* ℂ_[p] => PPlace.ofHom p σ = v)
        (fun σ => PadicComplex.log (σ u)))
  have he : algebraMap ℚ_[p] ℂ_[p] (localNormLog u (primeAboveEquiv F p v)) =
      embeddingLogSum (primeAboveEquiv F p v) u :=
    Classical.epsilon_spec
      (p := fun x : ℚ_[p] => algebraMap ℚ_[p] ℂ_[p] x =
        embeddingLogSum (primeAboveEquiv F p v) u)
      ⟨normLog p u v, h⟩
  exact (algebraMap ℚ_[p] ℂ_[p]).injective (he.trans h.symm)

public theorem grossKuzmin_localNormLog_of_completion (hG : GrossKuzmin)
    (F : Type) [Field F] [NumberField F] (p : ℕ) [Fact p.Prime]
    (x : PrimeAbove F p → ℚ_[p]) :
    x ∈ Submodule.span ℚ_[p] (Set.range
      (fun u : (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ => localNormLog (u.val : F))) ↔
    ∑ᶠ v, x v = 0 := by
  classical
  let e := primeAboveEquiv F p
  let L := LinearEquiv.funCongrLeft ℚ_[p] ℚ_[p] e
  let U := (Algebra.adjoin (𝓞 F) {(p : F)⁻¹})ˣ
  let s := Set.range (fun u : U => localNormLog (u.val : F) (p := p))
  let t := Set.range (fun u : U => normLog p (u.val : F))
  have hmap : L.toLinearMap '' s = t := by
    have hfun (u : U) : L (localNormLog (u.val : F) (p := p)) = normLog p (u.val : F) :=
      funext fun v => localNormLog_eq (u.val : F) v
    ext y
    constructor
    · rintro ⟨_, ⟨u, rfl⟩, rfl⟩
      exact ⟨u, (hfun u).symm⟩
    · rintro ⟨u, rfl⟩
      exact ⟨_, ⟨u, rfl⟩, hfun u⟩
  have hm : x ∈ Submodule.span ℚ_[p] s ↔ L x ∈ Submodule.span ℚ_[p] t := by
    rw [← hmap, ← Submodule.map_span, Submodule.mem_map]
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, he⟩ => L.injective he ▸ hy⟩
  let : Fintype (PrimeAbove F p) := Fintype.ofEquiv _ e
  have hsum : ∑ v, L x v = ∑ᶠ v, x v := by
    rw [finsum_eq_sum_of_fintype]
    exact Equiv.sum_comp e x
  exact hm.trans ((hG F p (L x)).trans (by rw [hsum]))

end OAI.NumberTheory.Transcendence.PadicLogarithms
