module

public import OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc
public import OAI.NumberTheory.Langlands.FinPlace.PrimeLemmas
public import OAI.NumberTheory.Langlands.LocalWeil.LocalBasic
public import OAI.NumberTheory.Langlands.FinPlace.FrobProjection
import OAI.NumberTheory.Langlands.PlacesRational

/-! Time and Galois projection of local Weil is the prime contact support. -/

public section

namespace OAI.NumberTheory.Langlands.FinPlace.Induces

open _root_.NumberField

variable {L k : Type} [Field L] [NumberField L] [IsGalois ℚ L]
    [NontriviallyNormedField k] [LocalFld k] [IsUltrametricDist k]
    {v : FinPlace L} {g : ℚ →+* k} {f : L →+* AlgClosure k}
    (h : v.Induces g f)
    (r : AbsGal k →* Gal(L/ℚ)) (hr : ∀ t y, t (f y) = f (r t y))

include h hr

-- Same proof as LField.Visible.isFrobPow_visible with general k.
theorem frob_iff (σ : Gal(L/ℚ)) (i : ℤ) :
    v.IsFrobPow σ i ↔ ∃ t, AbsGal.degree k t = .ofAdd i ∧ r t = σ := by
  have map := h.map_inertia r hr
  obtain ⟨s, hs, he⟩ : ∃ t, AbsGal.degree k t = .ofAdd 1 ∧ r t = v.arFrob ℚ := by
    obtain ⟨t, ht⟩ := AbsGal.degree_surjective k (.ofAdd 1)
    have : v.arFrob ℚ * (r t)⁻¹ ∈ v.inertia ℚ :=
      IsArithFrobAt.mul_inv_mem_inertia (v.isArithFrobAt ℚ) (h.isArithFrobAt (hr t) ht)
    rw [← map] at this
    obtain ⟨s,hs,he⟩ := this
    exact ⟨s*t, by rw [map_mul,(AbsGal.mem_inertia ..).mp hs, one_mul, ht],
      by rw [map_mul, he, inv_mul_cancel_right]⟩
  have hd : AbsGal.degree k (s ^ i) = .ofAdd i := by
    rw [map_zpow, hs]
    change i • (1 : ZHat) = i
    simp
  rw [FinPlace.isFrobPow_iff, ← map, zpow_neg, ← he, ← map_zpow]
  constructor
  · rintro ⟨t, ht, he⟩
    exact ⟨t * s ^ i, by rw [map_mul, (AbsGal.mem_inertia ..).mp ht, one_mul, hd],
      by rw [map_mul, he, inv_mul_cancel_right]⟩
  · rintro ⟨t, ht, rfl⟩
    exact ⟨t * (s ^ i)⁻¹, (AbsGal.mem_inertia ..).mpr
      (by rw [map_mul, map_inv, ht, hd, mul_inv_cancel]),
      by rw [map_mul, map_inv]⟩

end OAI.NumberTheory.Langlands.FinPlace.Induces

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc

open LocalWeil

variable (p : FinPlace ℚ) (g : ClosureHom ℚ p.Comp) (F : GField)
    (v : FinPlace F) (hv : place g F = v.toPlace)

include hv

theorem prime_support (t σ) :
    (t,σ) ∈ insert 1 v.primeLambda.support ↔
    ∃ w, ntime _ w = t ∧ F.proj (g.galMap (toGalois _ w)) = σ := by
  have h : v.Induces g.base (emb g F) :=
    ⟨dense g, emb_base g F, fun _ => by rw [← hv, place, Place.abv_ofEmb]⟩
  let r := F.proj.comp g.galMap.toMonoidHom
  have frob := h.frob_iff r (fun t y => (emb_proj g F t y).symm) σ
  have q : Real.log (resCard p.Comp) = logPrime v.p := by
    rw [← h.q, FinPlace.q_rat, FinPlace.p_restrict]
    rfl
  rw [Set.mem_insert_iff, v.mem_support_primeLambda]
  constructor
  · rintro (e|⟨⟨i,σ',hv,e⟩,-⟩)
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      exact ⟨1,map_one _,by simp⟩
    · obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
      obtain ⟨τ, ht, he⟩ := (frob _).mp hv
      obtain ⟨w, rfl, hw⟩ := exists_lift_na τ i (congrArg Multiplicative.toAdd ht)
      refine ⟨w, Multiplicative.toAdd.injective ?_, he⟩
      rw [ntime_apply_na, hw, q]
      rfl
  · rintro ⟨w,rfl,rfl⟩
    apply or_iff_not_imp_left.mpr
    intro h
    refine ⟨⟨_,_,(frob _).mpr ⟨_, Multiplicative.toAdd.injective (degree_toGalois w), rfl⟩, ?_⟩, h⟩
    rw [FinPlace.pitchPoint]
    congr 1
    exact Multiplicative.toAdd.injective (by rw [ntime_apply_na, q]; rfl)

end OAI.NumberTheory.Langlands.FundamentalCurve.RatLoc
