module

public import OAI.NumberTheory.Transcendence.MumfordTate.F.Pairing
import OAI.NumberTheory.Transcendence.MumfordTate.Realization.Base
import OAI.NumberTheory.Transcendence.Arith.Relative
import OAI.NumberTheory.Transcendence.Arith.Local.Frob
import Mathlib.Tactic.Group

/-!
# Refinement by cyclic components

To compare more finely than conjugacy in the full group, descend to a
larger number field selected by the étale Frobenius at hand. Ensure
the chosen Frobenius fixes that field; already this means unchanged
residue degree and thus unchanged crystalline Frobenius. No need to
control other Frobenius lifts on that extension; they can use other
fields to make their comparison to the same crystalline Frobenius.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.F

open Groups RSys Matrix Set Arith.Local Filter

variable {K : IntermediateField ℚ ℂ} [NumberField K]

private theorem cyclic_patch {α : Type} {F : Filter α}
    (P : ∀ L : IntermediateField ℚ ℂ, [NumberField L] → K ≤ L → α → Prop)
    (hP : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (h : K ≤ L), ∀ᶠ p in F, P L h p)
    (N : Subgroup (GK K)) (hn : IsOpen (N : Set (GK K))) :
    ∀ᶠ p in F, ∀ σ : GK K, ∃ (L : IntermediateField ℚ ℂ)
      (_ : NumberField L) (h : K ≤ L), P L h p ∧ σ.val ∈ GK L ∧
      ∀ τ : GK K, τ.val ∈ GK L → ∃ z : ℤ, τ * (σ ^ z)⁻¹ ∈ N := by
  let U := N.normalCore
  have hu : IsOpen (U : Set (GK K)) := by
    have := Subgroup.finiteIndex_iff_finite_quotient.mpr (N.quotient_finite_of_isOpen hn)
    exact U.isOpen_of_isClosed_of_finiteIndex (N.normalCore_isClosed (N.isClosed_of_isOpen hn))
  let q := QuotientGroup.mk' U
  have hk (σ) : q σ = 1 ↔ σ ∈ U := QuotientGroup.eq_one_iff _
  have := U.quotient_finite_of_isOpen hu
  have hp : ∀ᶠ p in F, ∀ x : GK K ⧸ U, ∃ (L : IntermediateField ℚ ℂ)
      (_ : NumberField L) (h : K ≤ L), P L h p ∧
      GKrel K L = (Subgroup.zpowers x).comap q := by
    refine eventually_all.mpr fun x => ?_
    obtain ⟨L, inst, h, e⟩ := exists_GKrel_eq ((Subgroup.zpowers x).comap q) (by
      apply Subgroup.isOpen_of_mem_nhds
      refine mem_of_superset (hu.mem_nhds U.one_mem) fun σ hσ => ?_
      change q σ ∈ Subgroup.zpowers x
      rw [(hk σ).mpr hσ]
      exact Subgroup.one_mem _)
    exact (hP L h).mono fun _ hp => ⟨_, inst, h, hp, e⟩
  refine hp.mono fun p hp σ => ?_
  obtain ⟨L, inst, h, hp, e⟩ := hp (q σ)
  refine ⟨L, inst, h, hp, ?_, fun τ hτ => ?_⟩
  · rw [← mem_GKrel, e]
    exact Subgroup.mem_zpowers _
  rw [← mem_GKrel, e] at hτ
  obtain ⟨z, hz⟩ := hτ
  refine ⟨z, N.normalCore_le ((hk _).mp ?_)⟩
  beta_reduce at hz
  rw [map_mul, map_inv, map_zpow, hz, mul_inv_cancel]

variable {n : Type} [DecidableEq n] [Fintype n] {X : Sys K n}

private lemma ssOrbit_cyclic {M G : Subgroup (GL n ℂ)} {x : GL n ℂ} (hle : M ≤ G)
    (h : ∀ g ∈ G, ∃ z : ℤ, g * (x ^ z)⁻¹ ∈ M) :
    ssOrbit M x = ssOrbit G x := by
  refine (image_mono hle).antisymm ?_
  rintro _ ⟨g, hg, rfl⟩
  obtain ⟨z, hz⟩ := h g hg
  refine ⟨_, hz, ?_⟩
  beta_reduce
  rw [mul_assoc g, ((commute_ssPart x).zpow_left z).inv_left.eq]
  group

private lemma ssOrbit_base (hc : X.ComparisonResults)
    {L : IntermediateField ℚ ℂ} (h : K ≤ L)
    (hb : (X.base h).ComponentComparison)
    (ℓ) (σ : GK K)
    (hk : ∀ τ : GK K, τ.val ∈ GK L → ∃ z : ℤ, τ * (σ ^ z)⁻¹ ∈ GKrel K X.componentField) :
    ssOrbit (X.mt RI.hod) (X.rho ℓ σ) = ssOrbit (X.base h).group (X.rho ℓ σ) := by
  refine ssOrbit_cyclic ((X.base h).mt_le_group RI.hod) fun g hg => ?_
  have hi := (X.base h).group.inv_mem hg
  obtain ⟨τ, hτ⟩ := hb.hits_component hi ℓ
  rw [hb.component hi, inv_inv, base_mt] at hτ
  let ρ := hc.etale.rhoHom ℓ
  let t : GK K := Subgroup.inclusion (GK_antitone h) τ
  change g * ρ t ∈ X.mt RI.hod at hτ
  obtain ⟨z, hz⟩ := hk (t⁻¹) ((GK L).inv_mem τ.property)
  have hr : ρ (t⁻¹ * (σ ^ z)⁻¹) ∈ X.mt RI.hod := (hc.components.kernel ℓ _).mpr hz
  have hm := (X.mt RI.hod).mul_mem hτ hr
  rw [map_mul, map_inv, map_inv, map_zpow, mul_assoc, mul_inv_cancel_left] at hm
  exact ⟨z, hm⟩

/-- Passage from coarse to refined matching. -/
theorem refine_paired {φ : Phi} (hc : X.ComparisonResults)
    (hb : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (h : K ≤ L),
      (X.base h).ComparisonResults)
    (hp : ∀ (L : IntermediateField ℚ ℂ) [NumberField L] (h : K ≤ L),
      ∀ᶠ p in cofinite, Paired (X.base h) φ (X.base h).group p) :
    ∀ᶠ p in cofinite, Paired X φ (X.mt RI.hod) p := by
  have := hc.components.numberField
  filter_upwards [cyclic_patch (fun _ _ h => Paired (X.base h) φ (X.base h).group)
    hp (GKrel K X.componentField) isOpen_GKrel] with p hp ι ℓ hℓ σ hσ
  obtain ⟨L, _, h, hp, hfix, hk⟩ := hp σ
  obtain ⟨hz, hm⟩ := hp ι ℓ hℓ _ (hσ.baseChange h hfix)
  have hcr : (X.base h).crBetti φ p ι = X.crBetti φ p ι := by
    unfold crBetti cr Phi.over
    rw [base_P, base_pp, hσ.resDeg_eq h hfix]
  change ZClosed _ ∧ ∀ τ,
    ssPart (twist τ (X.crBetti φ p ι)) ∈ ssOrbit (X.mt RI.hod) (X.rho ℓ σ)
  rw [ssOrbit_base hc h (hb L h).components ℓ σ hk, ← hcr]
  exact ⟨hz, hm⟩

end OAI.NumberTheory.Transcendence.MumfordTate.F
