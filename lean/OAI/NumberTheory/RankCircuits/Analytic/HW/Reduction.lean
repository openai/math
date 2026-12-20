module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Variable
public import Mathlib.AlgebraicGeometry.EllipticCurve.Reduction

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW.VC

open WeierstrassCurve
open IsDiscreteValuationRing IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
variable {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]


lemma good_of_iso (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K)
    [E.IsMinimal R] (c : VariableChange K) (h : c • E = W.map (algebraMap R K)) :
    HasGoodReduction R E := by
  have hint : WeierstrassCurve.IsIntegral R (c • E) := ⟨W, h⟩
  have eq : (valuation_Δ_aux R (c • E)).val = 1 := by
    rw [valuation_Δ_aux_eq_of_isIntegral, h, map_Δ, valuation_eq_one_iff_notMem]
    exact IsLocalRing.notMem_maximalIdeal.mpr W.isUnit_Δ
  constructor
  rw [← valuation_Δ_aux_eq_of_isIntegral]
  apply le_antisymm (valuation_Δ_aux R E).property
  have le := IsMinimal.val_Δ_maximal.2 hint
  simp only [one_smul] at le
  change (valuation_Δ_aux R E).val ≤ _ → (valuation_Δ_aux R (c • E)).val ≤ _ at le
  rw [eq] at le
  exact le (valuation_Δ_aux R E).property


local notation "ι" => algebraMap R K

lemma iso_lift (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (V W : WeierstrassCurve R) [V.IsElliptic] [W.IsElliptic] (c : VariableChange K)
    (h : c • V.map ι = W.map ι) : ∃ C : VariableChange R, C • V = W := by
  have hval (v : IsDedekindDomain.HeightOneSpectrum R) : valuation K v c.u = 1 := by
    have hunit (U : WeierstrassCurve R) [U.IsElliptic] :
        valuation K v (U.map ι).Δ = 1 := by
      rw [map_Δ, valuation_eq_one_iff_notMem]
      exact fun he => v.isPrime.ne_top (v.asIdeal.eq_top_of_isUnit_mem he U.isUnit_Δ)
    have hw := hunit W
    rw [← h, variableChange_Δ, Units.val_inv_eq_inv_val, map_mul, hunit, mul_one,
      map_pow, map_inv₀, pow_eq_one_iff_of_nonneg zero_le (by decide), inv_eq_one] at hw
    exact hw
  obtain ⟨u₀, hu₀⟩ := mem_integers_of_valuation_le_one K _ (fun v => (hval v).le)
  have hu : IsUnit u₀ := IsLocalRing.notMem_maximalIdeal.mp
    ((valuation_eq_one_iff_notMem (maximalIdeal R)).mp (hu₀.symm ▸ hval _))
  let u := hu.unit
  have eu : (algebraMap R K) u = c.u := hu₀

  have dv {x : R} (hx : IsUnit x) (y : R) {z : K} (e : ι x * z = ι y) :
      ∃ t : R, ι t = z := by
    refine ⟨↑hx.unit⁻¹ * y, ?_⟩
    rw [map_mul, ← e, ← mul_assoc, ← map_mul, hx.val_inv_mul, map_one, one_mul]
  obtain ⟨s, es⟩ := dv h₂ (u * W.a₁ - V.a₁) (z := c.s) (by
    simp only [map_ofNat, map_sub, map_mul, eu]
    rw [← map_a₁, ← h, variableChange_a₁, Units.val_inv_eq_inv_val, map_a₁]
    field_simp
    ring)
  obtain ⟨r, er⟩ := dv h₃ (u^2 * W.a₂ - V.a₂ + s * V.a₁ + s^2) (z := c.r) (by
    simp only [map_ofNat, map_sub, map_add, map_mul, map_pow, eu, es]
    rw [← map_a₂, ← h, variableChange_a₂, Units.val_inv_eq_inv_val, map_a₂, map_a₁]
    field_simp
    ring)
  obtain ⟨t, et⟩ := dv h₂ (u^3 * W.a₃ - V.a₃ - r * V.a₁) (z := c.t) (by
    simp only [map_ofNat, map_sub, map_mul, map_pow, eu, er]
    rw [← map_a₃, ← h, variableChange_a₃, Units.val_inv_eq_inv_val, map_a₃, map_a₁]
    field_simp
    ring)
  let C : VariableChange R := ⟨u,r,s,t⟩
  have e : C.map ι = c := by ext <;> assumption

  refine ⟨C, map_injective (IsFractionRing.injective R K) ?_⟩
  simp only [← map_variableChange, e, h]

theorem reduction_card (h₂ : IsUnit (2 : R)) (h₃ : IsUnit (3 : R))
    (W : WeierstrassCurve R) [W.IsElliptic] (E : WeierstrassCurve K) (c : VariableChange K)
    (h : c • E = W.map ι) :
    HasGoodReduction R (E.minimal R) ∧
      Nat.card ((E.minimal R).reduction R).toAffine.Point =
        Nat.card (W.map (IsLocalRing.residue R)).toAffine.Point := by
  let M := E.minimal R
  let c' := c * (E.exists_isMinimal R).choose⁻¹
  have h' : c' • M = W.map ι := by
    unfold c' M minimal
    rw [mul_smul, inv_smul_smul, h]
  have hg := good_of_iso W _ c' h'
  let V := M.integralModel R
  have eV : V.map ι = M := M.baseChange_integralModel_eq R
  have : V.IsElliptic := by
    rw [isElliptic_iff, ← IsLocalRing.notMem_maximalIdeal]
    exact (valuation_eq_one_iff_notMem (K := K) (maximalIdeal R)).mp (by
      rw [← map_Δ, eV]; exact hg.goodReduction)
  obtain ⟨C,e⟩ := iso_lift h₂ h₃ V W c' (by rwa [eV])
  refine ⟨hg, ?_⟩
  rw [← e, ← map_variableChange]
  exact (Nat.card_congr (Equiv.ofBijective _ (bij_point (V.map _) _))).symm


open WeierstrassCurve.Affine

theorem point_card_congr {L : Type*} [Field L] (e : K ≃+* L) (W : WeierstrassCurve K) :
    Nat.card W.toAffine.Point = Nat.card (W.map e.toRingHom).toAffine.Point := by
  rw [Nat.card_congr (nonsingularPointEquiv _), Nat.card_congr (nonsingularPointEquiv _)]
  exact Nat.card_congr (Equiv.optionCongr ((Equiv.prodCongr e.toEquiv e.toEquiv).subtypeEquiv
    (fun _ => (map_nonsingular _ (f := e.toRingHom) e.injective _ _).symm)))

theorem point_card_bound [Finite K] (W : WeierstrassCurve K) :
    0 < Nat.card W.toAffine.Point ∧ Nat.card W.toAffine.Point ≤ 2 * Nat.card K + 1 := by
  classical
  let pts := {xy : K × K // W.toAffine.Nonsingular xy.1 xy.2}
  rw [Nat.card_congr (nonsingularPointEquiv _)]
  change 0 < Nat.card (Option pts) ∧ Nat.card (Option pts) ≤ _
  let y₀ (x : K) := Classical.epsilon (W.toAffine.Equation x)
  let f : pts → Bool × K := fun ⟨(x,y),_⟩ => (decide (y = y₀ x), x)
  have hy (x y : K) (h : W.toAffine.Equation x y) (hne : y ≠ y₀ x) :
      y = W.toAffine.negY x (y₀ x) := by
    by_contra! h'
    exact hne (Y_eq_of_Y_ne h (Classical.epsilon_spec ⟨y,h⟩) rfl h')
  have inj : Function.Injective f := by
    rintro ⟨⟨x,y⟩,h⟩ ⟨⟨x',y'⟩,h'⟩ he
    simp only [f, Prod.mk.injEq, decide_eq_decide] at he
    obtain ⟨he,rfl⟩ := he
    have : y = y' := by
      by_cases hy' : y' = y₀ x
      · exact (he.mpr hy').trans hy'.symm
      · exact (hy x y h.1 (mt he.mp hy')).trans (hy x y' h'.1 hy').symm
    subst y'
    rfl
  let := Fintype.ofFinite K
  refine ⟨Nat.card_pos, ?_⟩
  simpa [Nat.card_eq_fintype_card] using Nat.card_le_card_of_injective f inj

end OAI.NumberTheory.RankCircuits.HW.VC
