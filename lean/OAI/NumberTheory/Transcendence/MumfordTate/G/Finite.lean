module

public import OAI.NumberTheory.Transcendence.MumfordTate.G.CrDefs
public import OAI.NumberTheory.Transcendence.MumfordTate.G.BaseDefs
public import OAI.NumberTheory.Transcendence.Groups.Structure.Theory
import OAI.NumberTheory.Transcendence.MumfordTate.G.EtStable
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.EtTopology
import OAI.NumberTheory.Transcendence.Groups.RSys.Hom
import OAI.NumberTheory.Transcendence.Groups.Affine.Basic
import OAI.NumberTheory.Transcendence.Groups.Spectrum
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Frobenius traces force finiteness

In weight zero with integral Frobenius, only finitely many Frobenius traces
are possible. Thus a reductive monodromy group is finite.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence

open Matrix

variable {n : Type} [DecidableEq n] [Fintype n]

/-! ## Bounds on eigenvalues and traces -/

section

variable {R : Type*} [NormedField R] {G : Type*} [TopologicalSpace G] [CompactSpace G] [Monoid G]

lemma norm_root_le_one_compact (ρ : G →* Matrix n n R) (hρ : Continuous ρ)
    (g : G) (x : R) (hx : (ρ g).charpoly.IsRoot x) : ‖x‖ ≤ 1 := by
  obtain ⟨v, hv, he⟩ := Groups.isRoot_charpoly_iff.mp hx
  obtain ⟨C, hC⟩ := isCompact_univ.exists_bound_of_continuousOn
    (hρ.matrix_mulVec (continuous_const (y := v))).continuousOn
  have pow (k : ℕ) : ρ (g ^ k) *ᵥ v = (x ^ k) • v := by
    induction k with
    | zero => simp
    | succ k ih => rw [pow_succ, map_mul, ← mulVec_mulVec, he, mulVec_smul, ih,
        pow_succ', mul_smul]
  by_contra! h
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (C / ‖v‖) h
  have h' := hC (g ^ k) trivial
  rw [pow, norm_smul, norm_pow] at h'
  exact ((div_lt_iff₀ (norm_pos_iff.mpr hv)).mp hk).not_ge h'

lemma norm_trace_le_card [IsAlgClosed R] {A : Matrix n n R}
    (h : ∀ x, A.charpoly.IsRoot x → ‖x‖ ≤ 1) :
    ‖A.trace‖ ≤ Fintype.card n := by
  rw [trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans
    ((Multiset.sum_map_le_sum_map _ (fun _ => 1)
      (fun x hx => h x (Polynomial.mem_roots'.mp hx).2)).trans ?_)
  rw [Multiset.map_const', Multiset.sum_replicate, nsmul_one]
  exact_mod_cast A.charpoly.card_roots'.trans_eq A.charpoly_natDegree_eq_dim

lemma norm_trace_le_one [IsAlgClosed R] [IsUltrametricDist R] {A : Matrix n n R}
    (h : ∀ x, A.charpoly.IsRoot x → ‖x‖ ≤ 1) :
    ‖A.trace‖ ≤ 1 := by
  rw [trace_eq_sum_roots_charpoly]
  by_cases he : A.charpoly.roots = 0
  · simp [he]
  obtain ⟨x, hx, hb⟩ :=
    IsUltrametricDist.isNonarchimedean_norm.multiset_image_add_of_nonempty id he
  rw [Multiset.map_id] at hb
  exact hb.trans (h x (Polynomial.mem_roots'.mp hx).2)

open Arith.Local in
lemma norm_padic_trace_le_one (p : Nat.Primes)
    (ρ : G →* Matrix n n ℚ_[p]) (hρ : Continuous ρ) (g : G) :
    ‖(ρ g).trace‖ ≤ 1 := by
  let i := algebraMap ℚ_[p] (PadicAlgCl p)
  rw [← norm_algebraMap' (PadicAlgCl p), AddMonoidHom.map_trace]
  exact norm_trace_le_one
    (norm_root_le_one_compact (i.mapMatrix.toMonoidHom.comp ρ)
      (hρ.matrix_map (continuous_algebraMap _ (PadicAlgCl p))) g)

end

open MumfordTate Arith.Local Filter

namespace Groups.RSys

variable {K : IntermediateField ℚ ℂ} {φ : Phi} {X : Sys K n}

lemma Etale.norm_trace_rhoAdic_le_one (hx : X.Etale) (ℓ σ) :
    ‖(X.rhoAdic ℓ σ).val.trace‖ ≤ 1 :=
  norm_padic_trace_le_one ℓ ((Units.coeHom _).comp (hx.rhoAdicHom ℓ).toMonoidHom)
    (Units.continuous_val.comp (hx.continuous_rhoAdic ℓ)) σ

lemma Etale.norm_trace_rho_rat_le_one (hx : X.Etale) (ℓ σ) {r : ℚ}
    (hr : (X.rho ℓ σ).val.trace = r) :
    ‖(r : ℚ_[ℓ])‖ ≤ 1 := by
  have : (X.rhoAdic ℓ σ).val.trace = r := by
    apply (stdEmb ℓ).injective
    rw [map_ratCast, AddMonoidHom.map_trace, ← hr, ← hx.map_rhoAdic]
    rfl
  exact this ▸ hx.norm_trace_rhoAdic_le_one ℓ σ

private lemma integer_of_integral (x : ℚ) (h : ∀ p : Nat.Primes, ‖(x : ℚ_[p])‖ ≤ 1) :
    ∃ z : ℤ, x = z := by
  refine ⟨x.num, ((Rat.den_eq_one_iff _).mp
    (Nat.eq_one_iff_not_exists_prime_dvd.mpr fun p hp => ?_)).symm⟩
  let : Fact p.Prime := ⟨hp⟩
  rw [← hp.coprime_iff_not_dvd, ← Padic.norm_natCast_eq_one_iff, ← PadicInt.coe_natCast]
  exact PadicInt.isUnit_iff.mp (PadicInt.isUnit_den x (h ⟨p, hp⟩))

private lemma trace_eq_of_charpoly {A : Matrix n n ℂ} {f : Polynomial ℚ}
    (h : A.charpoly = f.map (algebraMap ℚ ℂ)) :
    A.trace = ((-f.nextCoeff : ℚ) : ℂ) := by
  rw [trace_eq_neg_charpoly_nextCoeff, h, Polynomial.nextCoeff_map (algebraMap ℚ ℂ).injective]
  simp

/-- At good Frobenius elements, the trace is a bounded integer. -/
lemma integral_trace (hx : X.Etale) (ht : X.TraceAgreement φ)
    (hp : X.CrPure φ 0) (hi : X.CrIntegral φ)
    (hh : ∀ x, X.T (.hod x) = 1) :
    ∀ᶠ p : Nat.Primes in cofinite, ∀ (ι : qbar →+* PadicAlgCl p) σ, IsGeoFrobK K ι σ →
      ∃ z : ℤ, |z| ≤ Fintype.card n ∧
        ∀ ℓ, ℓ ≠ p → (X.rho ℓ σ).val.trace = z := by
  filter_upwards [ht 1 X.isHom_id, hp, hi hh] with p ht hp hi ι σ hσ
  simp only [dR_one, Matrix.mul_one] at ht
  obtain ⟨f, hcr, het⟩ := ht ι
  let r := -f.nextCoeff
  have hc : (X.cr φ p ι).val.trace = r := trace_eq_of_charpoly hcr
  have he ℓ (hne : ℓ ≠ p) : (X.rho ℓ σ).val.trace = r :=
    trace_eq_of_charpoly (het ℓ hne σ hσ)
  have hint (ℓ : Nat.Primes) : ‖(r : ℚ_[ℓ])‖ ≤ 1 := by
    by_cases h : ℓ = p
    · subst ℓ
      rw [show r = -f.nextCoeff from rfl, Rat.cast_neg, norm_neg, Polynomial.nextCoeff]
      split
      · simp
      exact hi ι f hcr _
    · exact hx.norm_trace_rho_rat_le_one ℓ σ (he ℓ h)

  obtain ⟨z, hz⟩ := integer_of_integral r hint
  simp only [hz, Rat.cast_intCast] at hc he
  refine ⟨z, ?_, he⟩
  have : |(z : ℝ)| ≤ Fintype.card n := by
    rw [← Complex.norm_intCast, ← hc]
    refine norm_trace_le_card fun x hx => ?_
    have e := hp ι x hx
    rw [zpow_zero] at e
    nlinarith
  exact_mod_cast this

theorem finite_etGroup_of_integral [StructureTheory] [FrobeniusDensity] [NumberField K]
    (hx : X.Etale) (ht : X.TraceAgreement φ)
    (hp : X.CrPure φ 0) (hi : X.CrIntegral φ)
    (hh : ∀ x, X.T (.hod x) = 1)
    (ℓ : Nat.Primes) (hr : Reductive (X.etGroup ℓ)) :
    Finite (X.etGroup ℓ) := by
  let d : ℤ := Fintype.card n
  let S : Set ℂ := (↑) '' Set.Icc (-d) d
  have hS : S.Finite := (Set.finite_Icc _ _).image _
  let Z := {g : GL n ℂ | g.val.trace ∈ S}
  have hZ : ZClosed Z := (zClosed_of_finite hS).preimage regular_units_val.matrix_trace
  apply (X.zClosed_etGroup ℓ).theory.finite_of_trace hr
  refine hS.subset (Set.range_subset_iff.mpr fun g =>
    hx.etGroup_subset hZ ?_ g.prop)
  have hd := FrobeniusDensity.dense K _
    ((eventually_cofinite_ne ℓ).and (integral_trace hx ht hp hi hh))
  have hc : IsClosed (X.rho ℓ ⁻¹' Z) := by
    let := zariski (GL n ℂ)
    exact IsClosed.preimage (hx.continuous_rho ℓ) hZ
  refine fun σ => closure_minimal ?_ hc (hd σ)
  rintro τ ⟨p, ⟨hne, hb⟩, ι, _, hτ⟩
  obtain ⟨z, hz, he⟩ := hb ι τ hτ
  exact ⟨z, abs_le.mp hz, (he ℓ hne.symm).symm⟩

end Groups.RSys
end OAI.NumberTheory.Transcendence
