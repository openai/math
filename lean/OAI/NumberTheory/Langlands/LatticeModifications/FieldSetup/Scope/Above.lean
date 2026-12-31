module

import Mathlib.Data.ZMod.QuotientGroup

import Mathlib.NumberTheory.NumberField.Discriminant.Different
import Mathlib.NumberTheory.RamificationInertia.Unramified

public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
import OAI.NumberTheory.Langlands.FinPlace.FrobOrder
import OAI.NumberTheory.Langlands.PlacesRational

@[expose] public section

/-! # Absolute factors and places

Above a good prime the absolute factors split into Frobenius orbits.
We give the precise multiplicity to avoid measure bounds in comparing
the time shifts and displacement exponents.
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope

open Algebra.Langlands

variable {F : Type} [Field F] [NumberField F]

section General

variable {E : Type} [Field E] [NumberField E] (v : FinPlace E)

private lemma restrict_perm (g : Gal(E/ℚ)) (σ : F →ₐ[ℚ] E) :
    v.restrict (algPerm F g σ).toRingHom = (g⁻¹ • v).restrict σ.toRingHom :=
  v.restrict_comp g.toRingHom σ.toRingHom

variable [IsGalois ℚ E]

private lemma fiber (σ τ : F →ₐ[ℚ] E) :
    v.restrict σ.toRingHom = v.restrict τ.toRingHom ↔
    ∃ g : v.decomp ℚ, algPerm F g.1 σ = τ := by
  constructor
  · intro h
    let := σ.toRingHom.toAlgebra
    have := IsGalois.tower_top_of_isGalois ℚ F E
    let g := AlgEquiv.ofBijective (τ.liftNormal E) (AlgHom.normal_bijective ℚ E E _)
    have e : algPerm F g σ = τ := AlgHom.ext (τ.liftNormal_commutes E)
    rw [← e, restrict_perm] at h
    change v.restrict (algebraMap F E) = (g⁻¹ • v).restrict (algebraMap F E) at h
    obtain ⟨s,hs⟩ := FinPlace.exists_smul_eq h
    refine ⟨⟨g * s.restrictScalars ℚ, (FinPlace.mem_decomp ..).mpr ?_⟩, ?_⟩
    · rw [mul_smul]
      exact (congrArg (g • ·) hs).trans (smul_inv_smul g v)
    · change algPerm F g (algPerm F (s.restrictScalars ℚ) σ) = τ
      rw [show algPerm F (s.restrictScalars ℚ) σ = σ from AlgHom.ext s.commutes, e]
  · rintro ⟨g,rfl⟩
    rw [restrict_perm,(FinPlace.mem_decomp ..).mp ((v.decomp ℚ).inv_mem g.2)]

private lemma card (σ : F →ₐ[ℚ] E) (u : FinPlace F) (hv : v.restrict σ.toRingHom = u) :
    Nat.card {τ : F →ₐ[ℚ] E // v.restrict τ.toRingHom = u} =
      u.ramIdx ℚ * u.inertiaDeg ℚ := by
  classical
  let := σ.toRingHom.toAlgebra
  have := IsGalois.tower_top_of_isGalois ℚ F E
  let := MulAction.compHom (F →ₐ[ℚ] E) ((algPerm F).comp (v.decomp ℚ).subtype)
  have Ho : MulAction.orbit (v.decomp ℚ) σ = {τ : F →ₐ[ℚ] E | v.restrict τ.toRingHom = u} := by
    ext τ; rw [←hv,Set.mem_ofPred,eq_comm,fiber]; rfl
  have Hs : Nat.card (MulAction.stabilizer (v.decomp ℚ) σ) = Nat.card (v.decomp F) := by
    symm
    apply Nat.card_congr
    refine Equiv.ofBijective (fun g => ⟨⟨g.val.restrictScalars ℚ, ?_⟩, ?_⟩) ?_
    · exact (FinPlace.mem_decomp ..).mpr ((FinPlace.mem_decomp ..).mp g.2)
    · change algPerm F (g.val.restrictScalars ℚ) σ = σ
      exact AlgHom.ext g.val.commutes
    · constructor
      · intro a b h
        exact Subtype.ext (AlgEquiv.restrictScalars_injective ℚ
          (congrArg Subtype.val (congrArg Subtype.val h)))
      · rintro ⟨⟨g,hg⟩,e⟩
        change algPerm F g σ = σ at e
        let b : Gal(E/F) := { g with commutes' := DFunLike.congr_fun e }
        exact ⟨⟨b,(FinPlace.mem_decomp ..).mpr ((FinPlace.mem_decomp ..).mp hg)⟩,rfl⟩
  let := Fintype.ofFinite (v.decomp ℚ)
  let := Fintype.ofFinite (MulAction.orbit (v.decomp ℚ) σ)
  let := Fintype.ofFinite (MulAction.stabilizer (v.decomp ℚ) σ)
  have h := MulAction.card_orbit_mul_card_stabilizer_eq_card_group (v.decomp ℚ) σ
  simp only [← Nat.card_eq_fintype_card] at h
  change v.restrict (algebraMap F E) = u at hv
  rw [Ho,Hs,FinPlace.card_decomp (K:=F),FinPlace.card_decomp (K:=ℚ),FinPlace.ramIdx_tower ℚ hv,
    FinPlace.inertiaDeg_tower ℚ hv,mul_mul_mul_comm (u.ramIdx ℚ)] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (v.ramIdx_pos F) (v.inertiaDeg_pos F)) h

end General

variable {S : FieldSetup F} {p : Nat.Primes} (l : S.Scope p)

/-- Place induced by an absolute embedding. -/
def above (σ : S.Emb) : AbovePrime F p :=
  ⟨l.v.val.restrict σ.toRingHom,(l.v.val.p_restrict _).trans l.v.property⟩

theorem above_surjective : Function.Surjective l.above := by
  intro u
  obtain ⟨σ⟩ := S.emb_nonempty
  obtain ⟨w,e⟩ := (FinPlace.restrict_surjective σ.toRingHom) u.val
  change w.restrict σ.toRingHom = u.val at e
  obtain ⟨g,h⟩ : ∃ g : Gal(S.E/ℚ), g • w = l.v.val :=
    FinPlace.exists_smul_eq (FinPlace.p_injective (by
      rw [FinPlace.p_restrict,FinPlace.p_restrict,l.v.property,
        ← w.p_restrict σ.toRingHom,e,u.property]))
  refine ⟨algPerm F g σ,Subtype.ext ?_⟩
  change l.v.val.restrict _ = _
  rw [restrict_perm, ←h, inv_smul_smul,e]

open _root_.NumberField in
private lemma ram_one (w : FinPlace F) (hw : ¬ (w.p.val : ℤ) ∣ NumberField.discr F) :
    w.ramIdx ℚ = 1 := by
  have e : w.ramIdx ℚ = w.absRamIdx := by simpa using FinPlace.absRamIdx_mul (w:=w) (K:=ℚ) rfl
  rw [e,w.absRamIdx_eq]
  have hp := Nat.prime_iff_prime_int.mp w.p.property
  apply ((not_dvd_discr_iff_isUnramifiedIn F (𝓞 F) hp).mp hw).ramificationIdx_eq_one
  constructor
  apply ((Ideal.span_singleton_prime hp.ne_zero).mpr hp).isMaximal
    (mt Ideal.span_singleton_eq_bot.mp hp.ne_zero) |>.eq_of_le Ideal.IsPrime.ne_top'
  simpa only [Ideal.span_singleton_le_iff_mem,Ideal.mem_under,map_natCast] using w.p_mem

include l in
theorem unramF (u : AbovePrime F p) : u.val.ramIdx ℚ = 1 :=
  ram_one _ (by rw [u.property];exact l.discF)

include l in
theorem unramE (w : AbovePrime S.E p) : w.val.ramIdx ℚ = 1 :=
  ram_one _ (by rw [w.property];exact l.discE)

theorem unram : l.v.val.ramIdx ℚ = 1 := l.unramE _

theorem above_card (u : AbovePrime F p) :
    Nat.card {σ // l.above σ = u} = u.val.inertiaDeg ℚ := by
  obtain ⟨σ,h⟩ := l.above_surjective u
  simp only [Subtype.ext_iff,above]
  rw [card _ σ _ (congrArg Subtype.val h),l.unramF,one_mul]

theorem inertia_bot : l.v.val.inertia ℚ = ⊥ := by
  rw [← Subgroup.card_eq_one, FinPlace.card_inertia,l.unram]

theorem decomp_iff (g : Gal(S.E/ℚ)) :
    g ∈ l.v.val.decomp ℚ ↔ ∃ i : ℤ, g = l.theta ^ i := by
  constructor
  · intro hg
    obtain ⟨i,hi⟩ := FinPlace.exists_zpow_arFrob ℚ l.v.val hg
    rw [l.inertia_bot,Subgroup.mem_bot,zpow_neg,mul_inv_eq_one] at hi
    exact ⟨i,hi⟩
  · rintro ⟨i,rfl⟩
    exact Subgroup.zpow_mem _ (FinPlace.arFrob_mem ..) i

theorem above_eq_iff {σ τ : S.Emb} :
    l.above σ = l.above τ ↔ ∃ i : ℤ, (l.perm ^ i) σ = τ := by
  rw [Subtype.ext_iff,above,above]
  change l.v.val.restrict σ.toRingHom = l.v.val.restrict τ.toRingHom ↔ _
  rw [fiber]
  simp only [Subtype.exists,decomp_iff,exists_prop,perm, ← map_zpow]
  exact ⟨by rintro ⟨_,⟨i,rfl⟩,e⟩; exact ⟨i,e⟩, fun ⟨i,e⟩ => ⟨_,⟨i,rfl⟩,e⟩⟩

theorem theta_zpow_eq (i : ℤ) :
    l.theta ^ i = 1 ↔ (l.v.val.inertiaDeg ℚ : ℤ) ∣ i := by
  rw [← FinPlace.arFrob_zpow_mem, l.inertia_bot,Subgroup.mem_bot];rfl

theorem theta_pow : l.theta ^ l.v.val.inertiaDeg ℚ = 1 := by
  simpa using (l.theta_zpow_eq _).mpr dvd_rfl

theorem perm_period (σ : S.Emb) :
    Function.minimalPeriod l.perm σ = (l.above σ).val.inertiaDeg ℚ := by
  classical
  have e : MulAction.orbit (Subgroup.zpowers l.perm) σ = {τ | l.above τ = l.above σ} := by
    ext τ
    rw [Set.mem_ofPred,eq_comm (a:=l.above τ),l.above_eq_iff]
    constructor
    · rintro ⟨⟨_,i,rfl⟩,h⟩
      exact ⟨i,h⟩
    · rintro ⟨i,h⟩
      exact ⟨⟨_,i,rfl⟩,h⟩
  let := Fintype.ofFinite (MulAction.orbit (Subgroup.zpowers l.perm) σ)
  rw [show Function.minimalPeriod l.perm σ = _ from MulAction.minimalPeriod_eq_card l.perm σ,
    ← Nat.card_eq_fintype_card,e]
  exact l.above_card _

end OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope
