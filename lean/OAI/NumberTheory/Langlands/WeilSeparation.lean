module

public import OAI.NumberTheory.Langlands.LocalWeil.Degree
public import OAI.NumberTheory.Langlands.PlacesGalois
public import Mathlib.Algebra.Group.Conj
import Mathlib.Data.Int.Interval
import OAI.NumberTheory.Langlands.Place.Prolongation
import OAI.NumberTheory.Langlands.AbsGal.Unique
import Mathlib.Analysis.Normed.Unbundled.RingSeminorm

/-!
# Global separation of local Weil conjugacy classes
-/

/-!
## Conjugacy in nonzero degree

In groups equipped with Weil degree, the conjugacy class of an element
of nonzero degree is compact. Thus no such classes merge upon passing
to the completion (in our use, local Weil to Galois for finite places).
-/

public section

namespace OAI.NumberTheory.Langlands.WeilDegree

open Set

variable {W : Type*} [Group W] [TopologicalSpace W] [WeilDegree W]

lemma isCompact_deg_eq (d : ℤ) : IsCompact {x : W | deg x = d} := by
  obtain ⟨y, rfl⟩ := (deg_surjective (W := W)) d
  have e : {x : W | deg x = deg y} = (· * y) '' {x : W | deg x = 0} := by
    ext x
    constructor
    · intro (h : deg x = deg y)
      exact ⟨x / y, by simp [h], div_mul_cancel ..⟩
    · rintro ⟨z, (h : deg z = 0), rfl⟩
      simp [h]
  rw [e]
  exact compact_ker.image (continuous_id.mul continuous_const)

lemma isCompact_deg_preimage {S : Set ℤ} (h : S.Finite) :
    IsCompact (deg ⁻¹' S : Set W) := by
  have e : (deg ⁻¹' S : Set W) = ⋃ d ∈ S, {x : W | deg x = d} := by ext; simp
  rw [e]
  exact h.isCompact_biUnion (fun d _ => isCompact_deg_eq d)

lemma isCompact_isConj {x : W} (hx : deg x ≠ 0) : IsCompact {y | IsConj x y} := by
  have e : {y | IsConj x y} =
      (fun g => g * x * g⁻¹) '' (deg ⁻¹' Ico 0 |deg x|) := by
    ext y
    rw [mem_ofPred, isConj_iff]
    constructor
    · rintro ⟨g, rfl⟩
      let m := -(deg g / deg x)
      refine ⟨g * x ^ m, ?_, ?_⟩
      · rw [mem_preimage, deg_mul, deg_zpow, show m = -(deg g / deg x) from rfl, neg_mul,
          ← sub_eq_add_neg, mul_comm, ← Int.emod_def]
        exact ⟨Int.emod_nonneg _ hx, Int.emod_lt_abs _ hx⟩
      · dsimp only
        rw [mul_inv_rev, mul_assoc g, ← mul_assoc, mul_assoc g,
          ((Commute.refl x).zpow_left m).mul_inv_cancel]
    · rintro ⟨g, -, rfl⟩; exact ⟨g, rfl⟩
  rw [e]
  exact (isCompact_deg_preimage (finite_Ico ..)).image
    ((continuous_id.mul continuous_const).mul continuous_id.inv)

end OAI.NumberTheory.Langlands.WeilDegree

end

/-!
## Nonzero-degree conjugacy classes are unchanged in local Galois
-/

public section

namespace OAI.NumberTheory.Langlands.LocalWeil

variable {K : Type} [NontriviallyNormedField K] [LocalFld K] [IsUltrametricDist K]
variable {x y : LocalWeil K}

lemma toGalois_ne_one (hx : WeilDegree.deg x ≠ 0) : toGalois K x ≠ 1 := by
  rw [← map_one (toGalois K), Ne, (injective_toGalois K).eq_iff]
  rintro rfl
  exact hx (WeilDegree.deg_one _)

lemma exists_isConj (hx : WeilDegree.deg x ≠ 0)
    {σ : AbsGal K} (h : IsConj (toGalois K x) σ) :
    ∃ z, IsConj x z ∧ toGalois K z = σ := by
  obtain ⟨g, rfl⟩ := isConj_iff.mp h
  clear h
  change _ ∈ toGalois K '' {z | IsConj x z}
  induction g using (denseRange_toGalois K).induction_on with
  | hp =>
    have hc := (WeilDegree.isCompact_isConj hx).image (toGalois K).continuous
    exact hc.isClosed.preimage ((continuous_id.mul continuous_const).mul continuous_id.inv)
  | ih w => exact ⟨_, isConj_iff.mpr ⟨w, rfl⟩, by simp⟩

lemma isConj_of_isConj_toGalois (hx : WeilDegree.deg x ≠ 0)
    (h : IsConj (toGalois K x) (toGalois K y)) : IsConj x y :=
  let ⟨_, h, e⟩ := exists_isConj hx h
  injective_toGalois K e ▸ h

end OAI.NumberTheory.Langlands.LocalWeil

end

/-!
## Separation of local Galois conjugacy classes

Nonidentity elements at distinct places aren't conjugate in the global
absolute Galois group. At the same place, even the global conjugator
must lift locally. Immediate from uniqueness of a stabilized prolongation.
-/

namespace OAI.NumberTheory.Langlands.Place

variable {F : Type} [Field F] [NumberField F]
variable {v w : Place F} {σ : AbsGal v.Comp}

private theorem preserves_norm {τ : AbsGal w.Comp} {g : AbsGal F} (hσ : σ ≠ 1)
    (h : g * v.loc.galMap σ * g⁻¹ = w.loc.galMap τ) :
    v = w ∧ ∀ x, ‖w.loc.bar (g x)‖ = ‖v.loc.bar x‖ := by
  have hne : v.loc.galMap σ ≠ 1 := by
    rw [← map_one v.loc.galMap, Ne, v.galMap_loc_injective.eq_iff]
    exact hσ
  have hg : g * v.loc.galMap σ = w.loc.galMap τ * g := by
    rw [← h, inv_mul_cancel_right]
  let a := (NormedField.toAbsoluteValue _).comp v.loc.bar.injective
  let b := (NormedField.toAbsoluteValue _).comp (w.loc.bar.comp g.toRingHom).injective
  have ha (x) : a (algebraMap F _ x) = v.abv x := by
    change ‖v.loc.bar _‖ = _
    rw [v.loc.commutes, norm_algebraMap', loc_base, norm_algebraMap]
  have hb (x) : b (algebraMap F _ x) = w.abv x := by
    change ‖w.loc.bar (g _)‖ = _
    rw [g.commutes, w.loc.commutes, norm_algebraMap', loc_base, norm_algebraMap]
  have e : a = b := by
    apply AbsGal.abv_unique hne ha hb
    · exact (v.loc.mem_range_galMap_iff_norm v.denseRange_loc _).mp ⟨σ, rfl⟩
    · intro x
      change ‖w.loc.bar ((g * v.loc.galMap σ) x)‖ = ‖w.loc.bar (g x)‖
      rw [hg]
      exact (w.loc.mem_range_galMap_iff_norm w.denseRange_loc _).mp ⟨τ, rfl⟩ (g x)
  exact ⟨Place.ext (fun x => by rw [← ha, ← hb, e]),
    fun x => congrArg (· x) e.symm⟩

public theorem eq_of_isConj_galMap {τ : AbsGal w.Comp} (hσ : σ ≠ 1)
    (h : IsConj (v.loc.galMap σ) (w.loc.galMap τ)) : v = w :=
  let ⟨_, h⟩ := isConj_iff.mp h
  (preserves_norm hσ h).1

public theorem mem_range_galMap_of_conj {τ : AbsGal v.Comp} {g : AbsGal F} (hσ : σ ≠ 1)
    (h : g * v.loc.galMap σ * g⁻¹ = v.loc.galMap τ) :
    g ∈ Set.range v.loc.galMap :=
  (v.loc.mem_range_galMap_iff_norm v.denseRange_loc g).mpr (preserves_norm hσ h).2

public theorem isConj_of_isConj_galMap {τ : AbsGal v.Comp}
    (h : IsConj (v.loc.galMap σ) (v.loc.galMap τ)) : IsConj σ τ := by
  obtain ⟨g, hg⟩ := isConj_iff.mp h
  by_cases hσ : σ = 1
  · have : σ = τ := v.galMap_loc_injective (by rw [← hg, hσ, map_one, mul_one, mul_inv_cancel])
    rw [this]
  · obtain ⟨u, rfl⟩ := mem_range_galMap_of_conj hσ hg
    exact isConj_iff.mpr ⟨u, v.galMap_loc_injective (by rw [map_mul, map_mul, map_inv, hg])⟩

end OAI.NumberTheory.Langlands.Place


/-!
## Conclusions
-/

public section

namespace OAI.NumberTheory.Langlands.FinPlace

open LocalWeil

variable {F : Type} [Field F] [NumberField F] {v w : FinPlace F}
variable {x : LocalWeil v.Comp}

lemma eq_of_isConj_loc {y : LocalWeil w.Comp} (hx : WeilDegree.deg x ≠ 0)
    (h : IsConj (v.loc.galMap (toGalois _ x)) (w.loc.galMap (toGalois _ y))) :
    v = w :=
  Place.finite.inj (Place.eq_of_isConj_galMap (toGalois_ne_one hx) h)

lemma isConj_of_isConj_loc {y : LocalWeil v.Comp} (hx : WeilDegree.deg x ≠ 0)
    (h : IsConj (v.loc.galMap (toGalois _ x)) (v.loc.galMap (toGalois _ y))) :
    IsConj x y :=
  isConj_of_isConj_toGalois hx (Place.isConj_of_isConj_galMap h)

end OAI.NumberTheory.Langlands.FinPlace

end
