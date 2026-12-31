module

public import OAI.NumberTheory.Langlands.FinPlace.Place
public import OAI.NumberTheory.Langlands.NormOnAlgebraicClosure
public import OAI.NumberTheory.Langlands.PadicLocalField
public import OAI.NumberTheory.Langlands.LocalFieldDegree

import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.PlacesRational

/-!
# Coherent places of located fields

Choose a localization `α : ClosureHom ℚ ℚ_[p]`. This picks out, compatibly
across all located fields, a place above p, called the visible place.
We relate decomposition, inertia and powers of Frobenius on located
Galois fields to representatives via `α`.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {p : ℕ} [hp : Fact p.Prime]

theorem ClosureHom.dense_padic (α : ClosureHom ℚ ℚ_[p]) : DenseRange α.base := by
  rw [Subsingleton.elim α.base (algebraMap ℚ ℚ_[p])]
  exact Padic.denseRange_ratCast p

namespace LField

variable (K : LField) (α : ClosureHom ℚ ℚ_[p])

@[expose] def localEmb : K →+* AlgClosure ℚ_[p] := α.bar.comp K.emb

/-- The place via the chosen prolongation. -/
def visible : FinPlace K := (Place.ofEmb_finite (K.localEmb α)).choose

theorem norm_localEmb (x : K) :
    ‖K.localEmb α x‖ = (K.visible α).toPlace.abv x := by
  unfold visible
  rw [(Place.ofEmb_finite (K.localEmb α)).choose_spec.1, Place.abv_ofEmb]

@[simp] theorem p_visible : (K.visible α).p = ⟨p, hp.out⟩ :=
  (Place.ofEmb_finite (K.localEmb α)).choose_spec.2.trans (resChar_padic p)

theorem restrict_visible (L : LField) (h : L ≤ K) :
    (K.visible α).restrict (incl h) = L.visible α := by
  apply Place.finite.inj
  change ((K.visible α).restrict (incl h)).toPlace = _
  refine Place.ext fun x => ?_
  rw [FinPlace.abv_restrict, ← norm_localEmb, ← norm_localEmb]
  simp only [localEmb, RingHom.comp_apply, emb_incl]

private theorem induces : (K.visible α).Induces α.base (K.localEmb α) where
  dense := α.dense_padic
  comm := DFunLike.congr_fun (Subsingleton.elim ((K.localEmb α).comp _)
    ((algebraMap _ _).comp α.base))
  norm := K.norm_localEmb α

end LField

namespace GField

variable (K : GField) (α : ClosureHom ℚ ℚ_[p])

theorem below_visible (L : GField) (h : L ≤ K) :
    (K.visible α).below h = L.visible α :=
  K.restrict_visible α _ (toLField_le.mpr h)

theorem visible_auto (σ : AbsGal ℚ) :
    K.visible (α.comp (.auto σ)) = (K.proj σ)⁻¹ • K.visible α := by
  apply Place.finite.inj
  refine Place.ext fun x => ?_
  change (K.visible _).toPlace.abv x =
    ((K.visible α).restrict (K.proj σ).toRingHom).toPlace.abv x
  rw [FinPlace.abv_restrict, ← K.norm_localEmb, ← K.norm_localEmb]
  change ‖α.bar (σ (K.emb x))‖ = ‖α.bar (K.emb (K.proj σ x))‖
  rw [K.emb_proj]

theorem exists_visible (v : FinPlace K) (hv : v.p.val = p) :
    ∃ α : ClosureHom ℚ ℚ_[p], K.visible α = v := by
  let α := ClosureHom.of (algebraMap ℚ ℚ_[p])
  obtain ⟨σ, hσ⟩ := FinPlace.exists_smul_eq (K := ℚ) (w := K.visible α) (w' := v)
    (FinPlace.p_injective (by
      rw [FinPlace.p_restrict, FinPlace.p_restrict, K.p_visible]
      exact Subtype.ext hv.symm))
  obtain ⟨τ, hτ⟩ := K.surjective_proj σ⁻¹
  exact ⟨α.comp (.auto τ), by rwa [visible_auto, hτ, inv_inv]⟩

/-- Projection from the local absolute group. -/
@[expose] def localProj : AbsGal ℚ_[p] →* K.G :=
  K.proj.comp α.galMap.toMonoidHom

theorem localEmb_localProj (t) (x : K) :
    K.localEmb α (K.localProj α t x) = t (K.localEmb α x) := by
  change α.bar (K.emb (K.proj (α.galMap t) x)) = t (α.bar (K.emb x))
  rw [K.emb_proj, α.bar_galMap]

theorem range_localProj :
    (K.localProj α).range = (K.visible α).decomp ℚ :=
  (K.induces α).range_eq _ (fun t x => (K.localEmb_localProj α t x).symm)

theorem map_localProj :
    (AbsGal.inertia ℚ_[p]).map (K.localProj α) = (K.visible α).inertia ℚ :=
  (K.induces α).map_inertia _ (fun t x => (K.localEmb_localProj α t x).symm)

theorem localProj_decomp (t) : K.localProj α t ∈ (K.visible α).decomp ℚ := by
  rw [← range_localProj]
  exact ⟨t, rfl⟩

theorem localProj_inertia {t} (ht : t ∈ AbsGal.inertia ℚ_[p]) :
    K.localProj α t ∈ (K.visible α).inertia ℚ := by
  rw [← map_localProj]
  exact ⟨t, ht, rfl⟩

theorem exists_arFrob :
    ∃ t, AbsGal.degree ℚ_[p] t = .ofAdd 1 ∧
      K.localProj α t = (K.visible α).arFrob ℚ := by
  let v : FinPlace K := K.visible α
  obtain ⟨t, ht⟩ := AbsGal.degree_surjective ℚ_[p] (.ofAdd 1)
  have h : v.arFrob ℚ * (K.localProj α t)⁻¹ ∈ v.inertia ℚ :=
    IsArithFrobAt.mul_inv_mem_inertia (v.isArithFrobAt ℚ)
      ((K.induces α).isArithFrobAt (fun x => (K.localEmb_localProj α t x).symm) ht)
  obtain ⟨s, hs, he⟩ := show _ ∈ (AbsGal.inertia ℚ_[p]).map (K.localProj α) from
    (K.map_localProj α).symm ▸ h
  exact ⟨s * t, by rw [map_mul, (AbsGal.mem_inertia ..).mp hs, one_mul, ht],
    by rw [map_mul, he, inv_mul_cancel_right]⟩

theorem isFrobPow_visible (g : K.G) (i : ℤ) :
    (K.visible α).IsFrobPow g i ↔
      ∃ t, AbsGal.degree ℚ_[p] t = .ofAdd i ∧ K.localProj α t = g := by
  obtain ⟨s, hs, he⟩ := K.exists_arFrob α
  have hd : AbsGal.degree ℚ_[p] (s ^ i) = .ofAdd i := by
    rw [map_zpow, hs]
    change i • (1 : ZHat) = i
    simp
  rw [FinPlace.isFrobPow_iff, ← map_localProj, zpow_neg, ← he, ← map_zpow]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t * s ^ i, by rw [map_mul, (AbsGal.mem_inertia ..).mp ht, one_mul, hd],
      by rw [map_mul, he, inv_mul_cancel_right]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * (s ^ i)⁻¹, (AbsGal.mem_inertia ..).mpr
      (by rw [map_mul, map_inv, ht, hd, mul_inv_cancel]),
      by rw [map_mul, map_inv]⟩

theorem isFrobPow_localProj {t} {i : ℤ} (ht : AbsGal.degree ℚ_[p] t = .ofAdd i) :
    (K.visible α).IsFrobPow (K.localProj α t) i :=
  (K.isFrobPow_visible ..).mpr ⟨t, ht, rfl⟩

theorem localProj_arFrob (hu : (K.visible α).ramIdx ℚ = 1) {t}
    (ht : AbsGal.degree ℚ_[p] t = .ofAdd 1) :
    K.localProj α t = (K.visible α).arFrob ℚ :=
  FinPlace.arFrob_unique hu
    ((K.induces α).isArithFrobAt (fun x => (K.localEmb_localProj α t x).symm) ht)

theorem unram_iff_visible {v : FinPlace ℚ} (hv : v.p.val = p) :
    v.Unram K ↔ ∀ t ∈ AbsGal.inertia ℚ_[p], α.galMap t ∈ K.U := by
  have e : (K.visible α).restrict (algebraMap ℚ K) = v :=
    FinPlace.p_injective (by rw [FinPlace.p_restrict, K.p_visible]; exact Subtype.ext hv.symm)
  rw [FinPlace.unram_iff_inertia e, ← map_localProj, ← le_bot_iff, Subgroup.map_le_iff_le_comap]
  simp_rw [← K.proj_eq_one]
  rfl

theorem unram_sup {v : FinPlace ℚ} (L : GField) :
    v.Unram (K ⊔ L : GField) ↔ v.Unram K ∧ v.Unram L := by
  let α := ClosureHom.of (algebraMap ℚ ℚ_[v.p.val])
  rw [unram_iff_visible _ α rfl, unram_iff_visible _ α rfl, unram_iff_visible _ α rfl,
    ← forall_and, toLField_sup, LField.U_sup]
  simp_rw [← forall_and]
  rfl

theorem unram_mono {K L : GField} (h : K ≤ L) {v : FinPlace ℚ}
    (hv : v.Unram L) : v.Unram K :=
  ((K.unram_sup L).mp (by rwa [sup_eq_right.mpr h])).1

end GField
end OAI.NumberTheory.Langlands
