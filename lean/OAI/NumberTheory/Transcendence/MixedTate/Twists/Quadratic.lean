module

public import OAI.NumberTheory.Transcendence.MixedTate.Twists.Comparator
import Mathlib.FieldTheory.Galois.Infinite

/-!
# Existence and uniqueness of quadratic twists
-/

@[expose] public section
noncomputable section
open WeierstrassCurve

namespace OAI.NumberTheory.Transcendence.MixedTate.Twists

open Modularity

theorem geo_map (E : EC ℚ) (i : qbar →+* qbar) :
    (geo E).map i = geo E := by
  change E.map (i.comp (algebraMap ℚ qbar)) = _
  rw [Subsingleton.elim (i.comp _) (algebraMap ℚ qbar)]

private theorem fixed_rat (x : qbar)
    (h : ∀ σ : Gal(↥qbar/ℚ), σ x = x) : ∃ r, algebraMap ℚ qbar r = x :=
  (InfiniteGalois.mem_bot_iff_fixed x).mpr h

theorem fixed_ec (E : EC qbar)
    (h : ∀ σ : Gal(↥qbar/ℚ), E.map σ.toRingHom = E) : ∃ E', geo E' = E := by
  obtain ⟨c₁, h₁⟩ := fixed_rat E.a₁ (fun σ => congrArg (fun X => X.a₁) (h σ))
  obtain ⟨c₂, h₂⟩ := fixed_rat E.a₂ (fun σ => congrArg (fun X => X.a₂) (h σ))
  obtain ⟨c₃, h₃⟩ := fixed_rat E.a₃ (fun σ => congrArg (fun X => X.a₃) (h σ))
  obtain ⟨c₄, h₄⟩ := fixed_rat E.a₄ (fun σ => congrArg (fun X => X.a₄) (h σ))
  obtain ⟨c₆, h₆⟩ := fixed_rat E.a₆ (fun σ => congrArg (fun X => X.a₆) (h σ))
  let W : WeierstrassCurve ℚ := ⟨c₁,c₂,c₃,c₄,c₆⟩
  have e : W.map (algebraMap ℚ qbar) = E.toWeierstrassCurve :=
    WeierstrassCurve.ext h₁ h₂ h₃ h₄ h₆
  have he : W.IsElliptic := by
    rw [isElliptic_iff]
    apply Ne.isUnit; intro hz
    exact ((isElliptic_iff E.toWeierstrassCurve).mp inferInstance).ne_zero
      (by rw [← e, map_Δ, hz, map_zero])
  exact ⟨⟨W⟩, EC.coe_injective e⟩

theorem quadratic_exists (E : EC ℚ) (D : ℤ) (hD : D ≠ 0) :
    ∃ E', Quadratic E E' D := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (D : qbar) (show 0 < 2 by decide)
  have hd0 : d ≠ 0 := by intro h; simp [h, hD, eq_comm] at hd
  let C : VariableChange qbar :=
    ⟨Units.mk0 d hd0, 0, -(geo E).a₁ / 2, -(geo E).a₃ / 2⟩
  have h (σ : Gal(↥qbar/ℚ)) :
      (σ d = d → C.map σ.toRingHom = C) ∧
      (σ d ≠ d → C.map σ.toRingHom = C * (geo E).negIso.c) := by
    constructor
    · intro e
      apply VariableChange.ext <;> simp [Units.ext_iff, map_ofNat, C, geo, e]
    · intro e
      have e' : σ d = -d :=
        (sq_eq_sq_iff_eq_or_eq_neg.mp (by rw [← map_pow, hd, map_intCast])).resolve_left e
      apply VariableChange.ext <;> simp [Units.ext_iff, map_ofNat, C, geo, e', VariableChange.mul_def] <;> ring
  obtain ⟨E', hE'⟩ := fixed_ec (C • geo E) (fun σ => by
    rw [EC.map_change, geo_map]
    by_cases e : σ d = d
    · rw [(h σ).1 e]
    rw [(h σ).2 e, mul_smul, EC.Iso.eq])
  exact ⟨E', hD, d, hd, ⟨C,hE'.symm⟩, h⟩

theorem fixed_iso {E F : EC ℚ} (f : (geo E).Iso (geo F))
    (h : ∀ σ : Gal(↥qbar/ℚ), f.c.map σ.toRingHom = f.c) : Nonempty (E.Iso F) := by
  obtain ⟨u,hu⟩ := fixed_rat f.c.u (fun σ => congrArg (fun X => X.u.val) (h σ))
  obtain ⟨r,hr⟩ := fixed_rat f.c.r (fun σ => congrArg (fun X => X.r) (h σ))
  obtain ⟨s,hs⟩ := fixed_rat f.c.s (fun σ => congrArg (fun X => X.s) (h σ))
  obtain ⟨t,ht⟩ := fixed_rat f.c.t (fun σ => congrArg (fun X => X.t) (h σ))
  have hu0 : u ≠ 0 := fun e => f.c.u.ne_zero (by rw [← hu, e, map_zero])
  let C : VariableChange ℚ := ⟨Units.mk0 u hu0, r, s, t⟩
  have hC : C.map (algebraMap ℚ qbar) = f.c := VariableChange.ext (Units.ext hu) hr hs ht
  refine ⟨⟨C,EC.map_injective (algebraMap ℚ qbar).injective ?_⟩⟩
  beta_reduce
  rw [EC.map_change, hC]
  exact f.eq

theorem Quadratic.unique {E E' E'' : EC ℚ} {D : ℤ}
    (h' : Quadratic E E' D) (h'' : Quadratic E E'' D) : Nonempty (E'.Iso E'') := by
  obtain ⟨-,d,hd,f,hf⟩ := h'
  obtain ⟨-,d',hd',g,hg⟩ := h''
  refine fixed_iso (f.trans g.symm) (fun σ => ?_)
  have equivalence : σ d = d ↔ σ d' = d' := by
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans hd'.symm) with rfl|rfl
    · rfl
    · rw [map_neg, neg_inj]
  change (VariableChange.mapHom σ.toRingHom) (f.c * g.c⁻¹) = f.c * g.c⁻¹
  rw [map_mul, map_inv]
  change f.c.map _ * (g.c.map _)⁻¹ = _
  by_cases h : σ d = d
  · rw [(hf σ).1 h, (hg σ).1 (equivalence.mp h)]
  · rw [(hf σ).2 h, (hg σ).2 (mt equivalence.mpr h), EC.Iso.trans_c, EC.Iso.trans_c,
      mul_inv_rev, mul_assoc, mul_inv_cancel_left]

end OAI.NumberTheory.Transcendence.MixedTate.Twists
