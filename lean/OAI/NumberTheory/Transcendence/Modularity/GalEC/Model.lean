module

public import OAI.NumberTheory.Transcendence.Modularity.GalEC.RedPair
public import OAI.NumberTheory.Transcendence.Modularity.GalEC.Integral

/-!
# Economical integral models
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.EC

open WeierstrassCurve

variable {R K : Type} [CommRing R] [Field K] [Algebra R K]

variable (K) in
/-- An integral model is economical if any variable change to another
integral model has inverse scaling factor integral. -/
def Economical (M : WeierstrassCurve R) : Prop :=
  ∀ (v : VariableChange K) (N : WeierstrassCurve R),
    v • M.map (algebraMap R K) = N.map (algebraMap R K) →
      ∃ b : R, algebraMap R K b = (v.u⁻¹ : Kˣ)

structure IsModel (E : WeierstrassCurve K) (M : WeierstrassCurve R) : Prop where
  iso : ∃ v : VariableChange K, v • E = M.map (algebraMap R K)
  eco : Economical K M

variable {M N : WeierstrassCurve R} {E : WeierstrassCurve K}

section

variable [IsIntegrallyClosedIn R K]

variable (K) in
lemma economical_of_semistable (h : IsUnit M.Δ ∨ IsUnit M.c₄) :
    Economical K M := by
  intro v N e
  have he : v⁻¹ • N.map (algebraMap R K) = M.map (algebraMap R K) := by
    rw [← e, inv_smul_smul]
  exact integral_change_u he h

lemma Economical.change (h : Economical K M) (h' : Economical K N)
    (v : VariableChange K)
    (e : v • M.map (algebraMap R K) = N.map (algebraMap R K)) :
    ∃ w : VariableChange R, w.map (algebraMap R K) = v ∧ w • M = N := by
  apply exists_change_of_unit e
  obtain ⟨b,hb⟩ := h v N e
  obtain ⟨a,ha⟩ := h' v⁻¹ M (by rw [← e, inv_smul_smul])
  have ha' : algebraMap R K a = v.u := by rw [ha]; rfl
  have he : a*b = 1 := by
    apply IsIntegralClosure.algebraMap_injective R R K
    rw [map_mul, map_one, ha', hb]
    exact v.u.mul_inv
  exact ⟨⟨a,b,he, (mul_comm _ _).trans he⟩, ha'⟩

lemma IsModel.change (h : IsModel E M) (h' : IsModel E N) :
    ∃ w : VariableChange R, w • M = N := by
  obtain ⟨v,e⟩ := h.iso
  obtain ⟨v',e'⟩ := h'.iso
  obtain ⟨w,-,hw⟩ := h.eco.change h'.eco (v' * v⁻¹) (by
    rw [mul_smul, ← e, inv_smul_smul, e'])
  exact ⟨w, hw⟩

lemma IsModel.redPair_eq (h : IsModel E M) (h' : IsModel E N)
    {k : Type} [Field k] (i : R →+* k) :
    redPair (M.map i) = redPair (N.map i) := by
  obtain ⟨w,rfl⟩ := h.change h'
  rw [← map_variableChange, redPair_change]

end

section Transport
variable {S L : Type} [CommRing S] [Field L] [Algebra S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K))
include e

lemma model_sq (M : WeierstrassCurve R) :
    (M.map i.toRingHom).map (algebraMap S L) =
      (M.map (algebraMap R K)).map j.toRingHom :=
  congrArg M.map e

lemma IsModel.transport (h : IsModel E M) :
    IsModel (E.map j.toRingHom) (M.map i.toRingHom) where
  iso := by
    obtain ⟨v,hv⟩ := h.iso
    refine ⟨v.map j.toRingHom, ?_⟩
    rw [map_variableChange, hv, model_sq i j e]
  eco := by
    intro w N he
    obtain ⟨v,rfl⟩ : ∃ v : VariableChange K, v.map j.toRingHom = w :=
      ⟨w.map j.symm.toRingHom, by
        rw [VariableChange.map_map, RingEquiv.toRingHom_comp_symm_toRingHom, VariableChange.map_id]⟩
    obtain ⟨N,rfl⟩ : ∃ N' : WeierstrassCurve R, N'.map i.toRingHom = N :=
      ⟨N.map i.symm.toRingHom, by
        rw [map_map, RingEquiv.toRingHom_comp_symm_toRingHom, WeierstrassCurve.map_id]⟩
    rw [model_sq i j e, model_sq i j e, map_variableChange] at he
    obtain ⟨b,hb⟩ := h.eco v N (WeierstrassCurve.map_injective j.toRingHom.injective he)
    exact ⟨i b, (RingHom.congr_fun e b).trans (congrArg j hb)⟩

end Transport

section DVR
open IsDiscreteValuationRing IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable (R) [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K]

lemma economical_integralModel (E : WeierstrassCurve K) [E.IsMinimal R] [E.IsElliptic] :
    Economical K (E.integralModel R) := by
  intro v N e
  rw [show (E.integralModel R).map (algebraMap R K) = E from baseChange_integralModel_eq ..] at e
  have : (v • E).IsIntegral R := ⟨⟨N,e⟩⟩
  have h := (IsMinimal.val_Δ_maximal (R := R) (W := E)).le (j := v) this
  rw [one_smul, ← Subtype.coe_le_coe, valuation_Δ_aux_eq_of_isIntegral,
    valuation_Δ_aux_eq_of_isIntegral, variableChange_Δ, map_mul, map_pow] at h
  refine mem_integers_of_valuation_le_one K _ fun w => ?_
  rw [show w = maximalIdeal R from HeightOneSpectrum.ext (IsLocalRing.eq_maximalIdeal w.isMaximal)]
  rw [← pow_le_one_iff_of_nonneg zero_le (by decide : 12 ≠ 0),
    ← mul_le_mul_iff_left₀ (((maximalIdeal R).valuation K).pos_iff.mpr E.isUnit_Δ.ne_zero), one_mul]
  exact h

variable (E)

lemma isModel_integralModel [E.IsElliptic] (F : WeierstrassCurve K) [F.IsMinimal R]
    (hi : ∃ v : VariableChange K, v • E = F) :
    IsModel E (F.integralModel R) := by
  obtain ⟨v,rfl⟩ := hi
  exact ⟨⟨v, (baseChange_integralModel_eq ..).symm⟩, economical_integralModel R _⟩

def model : WeierstrassCurve R :=
  (E.minimal R).integralModel R

lemma isModel [E.IsElliptic] : IsModel E (model R E) :=
  isModel_integralModel R E (E.minimal R) ⟨_,rfl⟩

open IsLocalRing

/-- Local parameter pair. -/
def localPair : ℤ × ℤ :=
  redPair ((model R E).map (residue R))

variable {E R}

lemma IsModel.localPair_eq [E.IsElliptic] (h : IsModel E M) :
    localPair R E = redPair (M.map (residue R)) := by
  exact (isModel R E).redPair_eq h _

lemma localPair_transport (E : WeierstrassCurve K) [E.IsElliptic]
    {S L : Type} [CommRing S] [Field L] [Algebra S L]
    [IsDomain S] [IsDiscreteValuationRing S] [IsFractionRing S L]
    (i : R ≃+* S) (j : K ≃+* L)
    (e : (algebraMap S L).comp i.toRingHom = j.toRingHom.comp (algebraMap R K)) :
    localPair S (E.map j.toRingHom) = localPair R E := by
  rw [((isModel R E).transport i j e).localPair_eq, (isModel R E).localPair_eq,
    ← redPair_equiv ((model R E).map (residue R)) (ResidueField.mapEquiv i), map_map, map_map]
  rw [show (ResidueField.mapEquiv i).toRingHom.comp (residue R) =
    (residue S).comp i.toRingHom from RingHom.ext (ResidueField.map_residue _)]

variable (R E)
variable (F : WeierstrassCurve K) [F.IsMinimal R]

lemma redPair_good (hg : F.HasGoodReduction R) :
    redPair (F.reduction R) =
      ((Nat.card (ResidueField R) : ℤ) + 1 - Nat.card (F.reduction R).toAffine.Point,
        (Nat.card (ResidueField R) : ℤ)) := by
  have := (hasGoodReduction_iff_isElliptic_reduction R).mp hg
  rw [redPair, ite_eq_left (F.reduction R).isUnit_Δ.ne_zero]

lemma redPair_bad_aux (h : ¬F.HasGoodReduction R) :
    ¬(F.reduction R).Δ ≠ 0 :=
  fun hn => h ((hasGoodReduction_iff_isElliptic_reduction R).mpr
    ⟨isUnit_iff_ne_zero.mpr hn⟩)

lemma c₄_reduction_eq_zero :
    (F.reduction R).c₄ = 0 ↔
      (valuation K (IsDiscreteValuationRing.maximalIdeal R)) F.c₄ < 1 := by
  rw [reduction, map_c₄, residue_eq_zero_iff, ← integralModel_c₄_eq R F,
    valuation_lt_one_iff_mem]
  rfl

open Classical in
lemma redPair_mul (hm : F.HasMultiplicativeReduction R) :
    redPair (F.reduction R) =
      ((if F.HasSplitMultiplicativeReduction R then 1 else -1),0) := by
  have hc : (F.reduction R).c₄ ≠ 0 := (c₄_reduction_eq_zero R F).not.mpr
    (by rw [hm.multiplicativeReduction]; exact lt_irrefl _)
  rw [redPair, ite_eq_right (redPair_bad_aux R F hm.not_hasGoodReduction), ite_eq_left hc]
  have hs : (tangentPoly (F.reduction R)).Splits ↔ F.HasSplitMultiplicativeReduction R := by
    rw [reduction, tangentPoly_map, hasSplitMultiplicativeReduction_iff]
    exact ⟨fun h => ⟨hm,h⟩, fun ⟨_,h⟩ => h⟩
  simp only [hs]

lemma redPair_additive (ha : F.HasAdditiveReduction R) :
    redPair (F.reduction R) = (0,0) := by
  rw [redPair, ite_eq_right (redPair_bad_aux R F ha.not_hasGoodReduction),
    ite_eq_right (not_not.mpr ((c₄_reduction_eq_zero R F).mpr ha.additiveReduction))]

open Polynomial in
lemma localPolynomial_eq :
    E.localPolynomial R =
      1 - C (localPair R E).1 * X + C (localPair R E).2 * X ^ 2 := by
  classical
  have : localPair R E = redPair ((E.minimal R).reduction R) := rfl
  rw [this, localPolynomial]
  rcases hasGoodReduction_or_hasMultiplicativeReduction_or_hasAdditiveReduction R
    (W := E.minimal R) with h|h|h
  · rw [ite_eq_left h, redPair_good R _ h]
  · rw [ite_eq_right h.not_hasGoodReduction, ite_eq_left h, redPair_mul R _ h]
    split <;> simp
  · have hn : ¬ (E.minimal R).HasSplitMultiplicativeReduction R :=
      fun hs => h.not_hasMultiplicativeReduction R hs.toHasMultiplicativeReduction
    rw [ite_eq_right h.not_hasGoodReduction, ite_eq_right hn, ite_eq_right h.not_hasMultiplicativeReduction,
      redPair_additive R _ h]
    simp

end DVR

end OAI.NumberTheory.Transcendence.Modularity.EC
