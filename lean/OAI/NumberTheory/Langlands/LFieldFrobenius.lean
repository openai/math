module

public import OAI.NumberTheory.Langlands.LFieldEnvelope
public import OAI.NumberTheory.Langlands.LFieldVisible
public import OAI.NumberTheory.Langlands.PlacesGalois
public import OAI.NumberTheory.Langlands.AbsGal.DegreeSurjective

import OAI.NumberTheory.Langlands.PlacesMackey
import OAI.NumberTheory.Langlands.FinPlace.Residue
import OAI.NumberTheory.Langlands.PadicIndices
import OAI.NumberTheory.Langlands.DegreeMap

/-!
# Frobenius labels via an intermediate field

Let F be a number field, with a closure embedding. This file provides:

* A localization square for any coherent choice of place at p.
* Hence given an arithmetic Frobenius label unramified and fixing F,
  it comes from a degree-one place of F (precisely, the restriction).
  Some conjugate of that place's arithmetic Frobenius realizes the label.
* Hence also that taking the normal envelope creates no new ramification
  beyond the ramification in the Galois closure of F and the given finite quotient.
-/

public noncomputable section

namespace OAI.NumberTheory.Langlands

variable {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]

namespace LField

variable {K : LField} {ι : ClosureHom ℚ F}

/-- The local fiber product property at a coherent place; `σ` accounts for
the choice of `w.loc`. -/
theorem square_visible (h : of ι ≤ K) (α : ClosureHom ℚ ℚ_[p]) (w : FinPlace F)
    (hw : (K.visible α).restrict (map h).base = w) :
    ∃ b : ClosureHom ℚ_[p] w.Comp, Continuous b.base ∧ ∃ σ : AbsGal F,
      (∀ t, α.galMap t ∈ ι.range ↔ t ∈ b.range) ∧
      ∀ s, α.galMap (b.galMap s) = ι.galMap (σ * w.loc.galMap s * σ⁻¹) := by
  have : Fact (w.p.val = p) := ⟨by rw [← hw, FinPlace.p_restrict, p_visible]⟩
  have h₁ : ι.locPlace α 1 = w.toPlace := by
    rw [← hw]
    refine Place.ext fun x => ?_
    rw [ClosureHom.abv_locPlace, ClosureHom.locEmb_apply, FinPlace.abv_restrict,
      ← K.norm_localEmb]
    simp [localEmb]
  let b := ClosureHom.of (algebraMap ℚ_[p] w.Comp)
  have hb : Continuous b.base := continuous_algebraMap ..
  obtain ⟨r, hr⟩ := ι.exists_isLocRep α w.loc b
    (DFunLike.congr_fun (Subsingleton.elim (b.base.comp α.base) (w.loc.base.comp ι.base)))
  have he : ι.locPlace α r = ι.locPlace α 1 :=
    (hr.locPlace hb).trans (w.toPlace.ofLocal_comp.trans h₁.symm)
  obtain ⟨t, σ, ht⟩ := (ι.locPlace_eq_iff α α.dense_padic).mp he
  rw [one_mul] at ht
  let b' := b.comp (.auto t⁻¹)
  have h' : ι.IsLocRep α w.loc b' (ι.galMap σ) := fun x => by
    rw [← ht]
    change b.bar (t.symm _) = _
    rw [AlgEquiv.mul_apply, α.bar_galMap, AlgEquiv.symm_apply_apply, hr]
  refine ⟨b', hb, σ, fun u => ?_, fun s => ?_⟩
  · rw [← h'.mem_range_iff α.dense_padic w.toPlace.denseRange hb]
    have hσ : ι.galMap σ ∈ ι.range := ⟨σ, rfl⟩
    rw [ι.range.mul_mem_cancel_right hσ,
      ι.range.mul_mem_cancel_left (ι.range.inv_mem hσ)]
  · rw [map_mul, map_mul, map_inv, ← h'.comm s, mul_inv_cancel_right]

end LField

namespace FinPlace

open Langlands

private theorem zHat_pow_one {n : ℕ} {x : Multiplicative ZHat} (hn : 0 < n)
    (h : x ^ n = .ofAdd 1) : n = 1 := by
  by_contra hne
  have : Fact (1 < n) := ⟨by omega⟩
  change n • x.toAdd = (1 : ZHat) at h
  simpa [nsmul_eq_mul] using congrArg (ZHat.toZMod n) h

variable {K : GField} {ι : ClosureHom ℚ F}

/-- Frobenius labels fixing F come from a degree-one place, and from a
conjugate in the absolute Galois group of F of that place's arithmetic Frobenius. -/
theorem frobenius_label (h : LField.of ι ≤ K.toLField) (v : FinPlace K)
    (hu : v.ramIdx ℚ = 1) (hv : ∃ τ, K.proj (ι.galMap τ) = v.arFrob ℚ)
    (w : FinPlace F) (hw : v.restrict (LField.map h).base = w) :
    w.q = v.p.val ∧ ∃ σ,
      K.proj (ι.galMap (σ * w.loc.galMap (AbsGal.aFrob w.Comp) * σ⁻¹)) = v.arFrob ℚ := by
  generalize hp : v.p.val = p
  have : Fact p.Prime := ⟨hp ▸ v.p.prop⟩
  obtain ⟨α, rfl⟩ := K.exists_visible v hp
  obtain ⟨b, hb, σ, hr, hs⟩ := LField.square_visible h α w hw
  obtain ⟨t, ht, he⟩ := K.exists_arFrob α
  have ht' : t ∈ b.range := by
    rw [← hr]
    obtain ⟨τ, hτ⟩ := hv
    exact LField.mem_range_of_proj_eq h (he.trans hτ.symm) ⟨τ, rfl⟩
  have hd : resDegree ℚ_[p] w.Comp = 1 := by
    obtain ⟨s, rfl⟩ := ht'
    change AbsGal.degree _ (b.galMap s) = _ at ht
    rw [AbsGal.degree_galMap b hb] at ht
    exact zHat_pow_one (b.base.local_resDegree_pos hb) ht
  refine ⟨?_, σ, ?_⟩
  · rw [← resCard_comp, b.base.local_resCard_eq hb, hd, pow_one, resCard_padic]
  · rw [← hs]
    exact K.localProj_arFrob α hu
      (by rw [AbsGal.degree_galMap b hb, hd, pow_one, AbsGal.degree_aFrob])

end FinPlace

namespace ClosureHom

variable (ι : ClosureHom ℚ F) (U : OpenSubgroup (AbsGal F))

private theorem inertia_image_mem (hu : U.toSubgroup.Normal)
    (v : FinPlace ℚ) (hp : v.p.val = p)
    (hv : v.Unram (LField.of ι).normal)
    (hf : ∀ w : FinPlace F, w.p = v.p →
      ∀ s ∈ AbsGal.inertia w.Comp, w.loc.galMap s ∈ U)
    (α : ClosureHom ℚ ℚ_[p]) {t} (ht : t ∈ AbsGal.inertia ℚ_[p]) :
    α.galMap t ∈ U.toSubgroup.map ι.galMap.toMonoidHom := by
  let K := (LField.of ι).normal
  have h : LField.of ι ≤ K.toLField := LField.le_normal _
  let w := (K.visible α).restrict (LField.map h).base
  have hw : w.p = v.p := by
    rw [show w.p = (K.visible α).p from FinPlace.p_restrict .., K.p_visible]
    exact Subtype.ext hp.symm
  obtain ⟨b, hb, σ, hr, hs⟩ := LField.square_visible h α w rfl
  have ht' := (hr t).mp (LField.U_le_range h ((K.unram_iff_visible α hp).mp hv t ht))
  obtain ⟨s, rfl⟩ := ht'
  exact ⟨_, hu.conj_mem _ (hf w hw s ((b.galMap_mem_inertia hb s).mp ht)) σ, (hs s).symm⟩

theorem unram_envelope (hu : U.toSubgroup.Normal)
    (v : FinPlace ℚ) (hv : v.Unram (LField.of ι).normal)
    (hf : ∀ w : FinPlace F, w.p = v.p →
      ∀ s ∈ AbsGal.inertia w.Comp, w.loc.galMap s ∈ U) :
    v.Unram (ι.envelope U) := by
  let α := ClosureHom.of (algebraMap ℚ ℚ_[v.p.val])
  rw [GField.unram_iff_visible _ α rfl]
  intro t ht
  change _ ∈ (ι.envelope U).U.toSubgroup
  rw [ι.U_envelope]
  intro σ
  have hm := ι.inertia_image_mem U hu v rfl hv hf (α.comp (.auto σ⁻¹)) ht
  rw [comp_galMap_apply, auto_galMap_apply, inv_inv] at hm
  exact hm

end ClosureHom
end OAI.NumberTheory.Langlands
