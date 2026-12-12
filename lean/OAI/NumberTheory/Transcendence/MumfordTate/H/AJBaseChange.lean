module

public import OAI.NumberTheory.Transcendence.MumfordTate.H.AJKernels
public import Mathlib.RingTheory.Flat.TorsionFree

/-!
# Rational coefficients and kernel claims
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.MumfordTate.H.AJ

open Function ContinuousH1 TensorProduct
open scoped nonZeroDivisors

variable {C : Type} [AddCommGroup C]

section Flat

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
  (S : Type*) [CommRing S] [Algebra R S] [Module.Flat R S]

lemma baseChange_injective (f : M →ₗ[R] N) (hf : Injective f) :
    Injective (f.baseChange S) :=
  Module.Flat.lTensor_preserves_injective_linearMap f hf

lemma ker_baseChange (f : M →ₗ[R] N) :
    (f.baseChange S).ker = f.ker.baseChange S := by
  have h : Exact (f.ker.subtype.baseChange S) (f.baseChange S) :=
    Module.Flat.lTensor_exact S (f := f.ker.subtype) (g := f) fun x =>
      ⟨fun e => ⟨⟨x,e⟩,rfl⟩, by rintro ⟨⟨x,hx⟩,rfl⟩; exact hx⟩
  exact h.linearMap_ker_eq

private def quotientBC (K : Submodule R M) :
    ((S ⊗[R] M) ⧸ K.baseChange S) ≃ₗ[S] S ⊗[R] (M ⧸ K) :=
  Submodule.quotEquivOfEq _ _ (by rw [ker_baseChange, Submodule.ker_mkQ]) ≪≫ₗ
    (K.mkQ.baseChange S).quotKerEquivOfSurjective
      (LinearMap.baseChange_surjective S K.mkQ_surjective)

end Flat

lemma flatInj {R : Type} [CommRing R] {M : Type} [AddCommGroup M] [Module R M]
    (S : Type) [CommRing S] [Algebra R S] [Module.Flat R S] (K : Submodule R M) :
    FlatInj S K :=
  baseChange_injective S _ K.subtype_injective

private lemma finite_equiv {R M N : Type*} [CommRing R]
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (e : M ≃ₗ[R] N) (_ : Module.Finite R M) : Module.Finite R N :=
  .equiv e

private lemma finite_base {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (S : Type*) [CommRing S] [Algebra R S] (_ : Module.Finite R M) :
    Module.Finite S (S ⊗[R] M) := inferInstance

lemma quotientClaims (K : Submodule ℤ C) (h : Module.Finite ℤ (C ⧸ K)) :
    QuotientClaims K where
  finite := h
  flatQ := flatInj ℚ _
  finiteQ := finite_equiv (quotientBC ℚ K).symm (finite_base ℚ h)

lemma QuotientClaims.arch {K : Submodule ℤ C} (h : QuotientClaims K)
    {J : Type} [AddCommGroup J] (f : C →ₗ[ℤ] J) (hf : f.ker = K) :
    ArchClaims K f := by
  subst K
  have := h.finiteQ
  refine ⟨rfl, finite_equiv f.quotKerEquivRange h.finite, ker_baseChange _ _, ?_, ?_⟩
  · rw [← ker_baseChange] at this
    exact .equiv (f.baseChange ℚ).quotKerEquivRange
  · rw [← ker_baseChange]
    exact (f.baseChange ℚ).quotKerEquivRange.symm.finrank_eq

variable {Γ : Type} [Group Γ] {p : Nat.Primes}

namespace EtSpace
variable (B : EtSpace Γ p)

lemma toQ_injective : Injective B.toQ := by
  refine (injective_iff_map_eq_zero _).mpr ?_
  intro x hx
  obtain ⟨x, rfl⟩ := B.q_surjective x
  exact (Submodule.Quotient.mk_eq_zero _).mpr ((B.mem_torsion _).mpr hx)

lemma toQ_surj (x : B.Q) : ∃ (a : ℤ_[p]⁰) (y : B.Λ), B.toQ y = (a : ℤ_[p]) • x := by
  obtain ⟨⟨y, a⟩, hy⟩ := IsLocalizedModule.surj ℤ_[p]⁰ (TensorProduct.mk ℤ_[p] ℚ_[p] B.M 1) x
  exact ⟨a, B.q y, hy.symm⟩

variable [TopologicalSpace Γ]

lemma torsion_of_toH1Q_zero (x : B.H1) (hx : B.toH1Q x = 0) :
    ∃ a : ℤ_[p]⁰, (a : ℤ_[p]) • x = 0 := by
  obtain ⟨d, rfl⟩ := mk_surjective B.ρΛ x
  change ContinuousH1.mk B.ρQ (B.toQMap.Z d) = 0 at hx
  obtain ⟨b, hb⟩ := (mk_eq_zero _).mp hx
  obtain ⟨a, y, hy⟩ := B.toQ_surj b
  refine ⟨a, ?_⟩
  rw [← map_smul, mk_eq_zero]
  refine ⟨y, fun g => B.toQ_injective ?_⟩
  change B.toQ ((a : ℤ_[p]) • d.1 g) = _
  change ∀ g, B.toQ (d.1 g) = _ at hb
  rw [map_smul, hb, smul_sub, map_sub, toQ_comm, hy, LinearMap.map_smul_of_tower]

lemma injective_toH1Q : Injective (B.toH1Q.liftBaseChange ℚ_[p]) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨y,a⟩, hy⟩ := IsLocalizedModule.surj ℤ_[p]⁰
    (TensorProduct.mk ℤ_[p] ℚ_[p] B.H1 1) x
  change (a : ℤ_[p]) • x = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] y at hy
  have h : B.toH1Q y = 0 := by
    rw [← one_smul ℚ_[p] (B.toH1Q y), ← LinearMap.liftBaseChange_tmul, ← hy,
      LinearMap.map_smul_of_tower, hx, smul_zero]
  obtain ⟨b,hb⟩ := B.torsion_of_toH1Q_zero y h
  rw [← (IsLocalization.map_units ℚ_[p] a).smul_eq_zero,
    IsScalarTower.algebraMap_smul, hy, ← (IsLocalization.map_units ℚ_[p] b).smul_eq_zero,
    IsScalarTower.algebraMap_smul, ← tmul_smul, hb, tmul_zero]

variable {M : Type*} [AddCommGroup M] [Module ℤ M]

open TensorProduct.AlgebraTensorModule in
private lemma ker_rational (f : C →ₗ[ℤ] M) (g : M →ₗ[ℤ] B.H1)
    (hg : Injective (g.liftBaseChange ℤ_[p])) :
    (B.rational (g ∘ₗ f)).ker = (f.ker.baseChange ℚ).baseChange ℚ_[p] := by
  let i := B.toH1Q.liftBaseChange ℚ_[p] ∘ₗ
    (g.liftBaseChange ℤ_[p]).baseChange ℚ_[p] ∘ₗ
    (cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] M).symm.toLinearMap ∘ₗ
    (cancelBaseChange ℤ ℚ ℚ_[p] ℚ_[p] M).toLinearMap
  have hi : i.ker = ⊥ :=
    LinearMap.ker_eq_bot.mpr <| B.injective_toH1Q.comp <|
      (baseChange_injective _ _ hg).comp <|
        (cancelBaseChange ℤ ℤ_[p] ℚ_[p] ℚ_[p] M).symm.injective.comp
          (cancelBaseChange ℤ ℚ ℚ_[p] ℚ_[p] M).injective
  have h : B.rational (g ∘ₗ f) = i ∘ₗ (f.baseChange ℚ).baseChange ℚ_[p] := by
    refine AlgebraTensorModule.ext (fun a z => ?_)
    induction z with
    | add _ _ hz hw => rw [tmul_add, map_add, map_add, hz, hw]
    | tmul b x =>
      simp [rational, i]
      exact smul_comm ..
  rw [h, LinearMap.ker_comp_of_ker_eq_bot _ hi, ker_baseChange, ker_baseChange]

lemma claims (f : C →ₗ[ℤ] M) (hq : QuotientClaims f.ker)
    (g : M →ₗ[ℤ] B.H1) (hg : Injective (g.liftBaseChange ℤ_[p])) :
    B.Claims f.ker (g ∘ₗ f) := by
  have he : (g ∘ₗ f).liftBaseChange ℤ_[p] = g.liftBaseChange ℤ_[p] ∘ₗ f.baseChange ℤ_[p] :=
    AlgebraTensorModule.ext fun _ _ => by simp
  have heQ := B.ker_rational f g hg
  let e := (B.rational (g ∘ₗ f)).quotKerEquivRange.symm ≪≫ₗ
    Submodule.quotEquivOfEq _ _ heQ ≪≫ₗ quotientBC ℚ_[p] _
  refine ⟨flatInj _ _, ?_, flatInj _ _, heQ, ?_, ?_⟩
  · rw [he, LinearMap.ker_comp_of_ker_eq_bot _ (LinearMap.ker_eq_bot.mpr hg), ker_baseChange]
  · have := hq.finiteQ
    exact .equiv e.symm
  · rw [e.finrank_eq, Module.finrank_baseChange]

attribute [local instance high] Submodule.module in
private lemma claims' {M : Type*} [AddCommMonoid M] [Module ℤ M] (y : C →ₗ[ℤ] M)
    (hq : QuotientClaims y.ker) (g : M →ₗ[ℤ] B.H1)
    (hg : Injective ((g ∘ₗ y.range.subtype).liftBaseChange ℤ_[p])) :
    B.Claims y.ker (g ∘ₗ y) := by
  let : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℤ
  have e : y.rangeRestrict.ker = y.ker := by simp
  rw [← e, ← show (g ∘ₗ y.range.subtype) ∘ₗ y.rangeRestrict = g ∘ₗ y from rfl]
  exact B.claims y.rangeRestrict (e.symm ▸ hq) _ hg

end EtSpace

namespace Space

attribute [local instance high] Submodule.module in
private lemma quotientClaims_range {M : Type*} [AddCommMonoid M] [Module ℤ M] (y : C →ₗ[ℤ] M)
    (hf : Module.Finite ℤ y.range) : QuotientClaims y.ker :=
  letI : AddCommGroup M := Module.addCommMonoidToAddCommGroup ℤ
  quotientClaims _ (finite_equiv y.quotKerEquivRange.symm hf)

lemma Solver.claims [TopologicalSpace Γ] {B : Space Γ} {P : Space Γ → Prop} (h : Solver P B)
    (y : C →ₗ[ℤ] B.H1)
    (hy : ∀ c, ∃ V, P V ∧ ∃ (i : B.Map V) (u : V.arch.M), i.Lift u (y c)) :
    QuotientClaims y.ker ∧
      ∀ p, (B.et p).Claims y.ker (LinearMap.proj p ∘ₗ y) := by
  obtain ⟨hf, hi⟩ := h.subgroup y.range (by rintro _ ⟨c,rfl⟩; exact hy c)
  have hq := quotientClaims_range (M := B.H1) y hf
  exact ⟨hq, fun p => (B.et p).claims' y hq (LinearMap.proj p) (hi p)⟩

end Space

open Submodule.IsPrincipal

/-- Joint detection by ℤ_p tensor products. -/
lemma eq_zero_of_forall_padic_tmul_zero {M : Type*} [AddCommGroup M] (x : M)
    (h : ∀ p : Nat.Primes, (1 : ℤ_[p]) ⊗ₜ[ℤ] x = 0) : x = 0 := by
  let f := LinearMap.toSpanSingleton ℤ M x
  suffices e : (generator f.ker).natAbs = 1 from
    (Int.isUnit_iff_natAbs_eq.mpr e).smul_eq_zero.mp (generator_mem f.ker)
  by_contra hn
  obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd hn
  have := Fact.mk hp
  have hm : (1 : ℤ_[p]) ⊗ₜ[ℤ] (1 : ℤ) ∈ f.ker.baseChange ℤ_[p] := by
    rw [← ker_baseChange, LinearMap.mem_ker, LinearMap.baseChange_tmul]
    simpa [f] using h ⟨p,hp⟩
  have aux (z : ℤ_[p] ⊗[ℤ] f.ker) :
      (p : ℤ_[p]) ∣ TensorProduct.rid ℤ _ (f.ker.subtype.baseChange ℤ_[p] z) := by
    induction z with
    | add _ _ h₁ h₂ => rw [map_add, map_add]; exact dvd_add h₁ h₂
    | tmul b a =>
      rw [LinearMap.baseChange_tmul, rid_tmul, zsmul_eq_mul]
      have : (p : ℤ) ∣ a.1 := by
        obtain ⟨c, hc⟩ := (mem_iff_eq_smul_generator _).mp a.2
        exact (Int.ofNat_dvd_left.mpr hd).trans ⟨c, hc.trans (mul_comm _ _)⟩
      apply dvd_mul_of_dvd_left
      simpa using map_dvd (algebraMap ℤ ℤ_[p]) this
  obtain ⟨z, hz⟩ := hm
  specialize aux z
  rw [hz, rid_tmul, one_smul, ← isUnit_iff_dvd_one,
    PadicInt.isUnit_iff, PadicInt.norm_p, inv_eq_one] at aux
  exact hp.ne_one (by exact_mod_cast aux)

end OAI.NumberTheory.Transcendence.MumfordTate.H.AJ
