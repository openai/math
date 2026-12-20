module

public import OAI.NumberTheory.RankCircuits.Analytic.HW.Local
public import OAI.NumberTheory.RankCircuits.EC.Atlas
public import Mathlib.AlgebraicGeometry.EllipticCurve.NormalForms

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.RankCircuits.HW

open WeierstrassCurve Filter

attribute [local instance] pFact

private lemma clear_denom (x y : ℚ) :
    ∃ (u : ℚˣ) (a b : ℤ), u^4 * x = a ∧ u^6 * y = b := by
  refine ⟨Units.mk0 (x.den * (y.den : ℚ)) (by positivity),
    x.den^3 * y.den^4 * x.num, x.den^6 * y.den^5 * y.num, ?_, ?_⟩
  all_goals
    rw [Units.val_mk0]
    push_cast
    rw [← Rat.mul_den_eq_num]
    ring


theorem exists_short (E : WeierstrassCurve ℚ) [E.IsElliptic] :
    ∃ (W : WeierstrassCurve ℤ), EC.Admissible W ∧
      ∃ c : VariableChange ℚ, c • E = W.map (Int.castRingHom ℚ) := by
  let : Invertible (2:ℚ) := invertibleOfNonzero (by norm_num)
  let : Invertible (3:ℚ) := invertibleOfNonzero (by norm_num)
  obtain ⟨c, hc⟩ := E.exists_variableChange_isShortNF
  obtain ⟨u, a, b, ha, hb⟩ := clear_denom (c • E).a₄ (c • E).a₆
  let s : VariableChange ℚ := ⟨u⁻¹,0,0,0⟩
  let W := EC.shortCurve a b
  have e : (s * c) • E = W.map (Int.castRingHom ℚ) := by
    rw [mul_smul]
    generalize h : c • E = F at *
    ext <;> simp [variableChange_def, W, EC.shortCurve, s,
      a₂_of_isShortNF, ha, hb]
  refine ⟨W, ⟨rfl, rfl, rfl, fun h => ?_⟩, _, e⟩
  exact ((s*c) • E).isUnit_Δ.ne_zero (by rw [e, map_Δ, h, map_zero])


lemma eventually_large (n : ℕ) : ∀ᶠ p : Nat.Primes in cofinite, n < p.val :=
  (Set.finite_Iic n).preimage Subtype.val_injective.injOn |>.subset
    (fun p hp => show p.val ≤ n from not_lt.mp hp)

private lemma eventually_unit (n : ℤ) (hn : n ≠ 0) :
    ∀ᶠ p : Nat.Primes in cofinite, IsUnit (n : PadicInt p.val) := by
  filter_upwards [eventually_large n.natAbs] with p hp
  rw [← IsLocalRing.notMem_maximalIdeal, ← IsLocalRing.residue_eq_zero_iff]
  intro he
  have h := congrArg PadicInt.residueField he
  rw [map_intCast, map_intCast, map_zero, ZMod.intCast_zmod_eq_zero_iff_dvd] at h
  exact hp.not_ge (Nat.le_of_dvd (Int.natAbs_pos.mpr hn)
    (by simpa using Int.natAbs_dvd_natAbs.mpr h))


open Polynomial in
theorem eventually_lp {E : WeierstrassCurve ℚ} {W : WeierstrassCurve ℤ} (hW : W.Δ ≠ 0)
    (c : VariableChange ℚ) (e : c • E = W.map (Int.castRingHom ℚ)) :
    ∀ᶠ p in cofinite, lp E p =
      1 - C (EC.curveTrace W p) * X + C (p.val : ℤ) * X^2 := by
  filter_upwards [eventually_unit _ hW, eventually_unit 2 (by decide), eventually_unit 3 (by decide)]
    with p h h₂ h₃
  norm_num at h₂ h₃
  let V := W.map (Int.castRingHom (PadicInt p.val))
  have : V.IsElliptic := by simpa [V, isElliptic_iff] using h
  obtain ⟨hg,he⟩ := VC.reduction_card h₂ h₃ V (E.baseChange (Padic p.val))
    (c.map (algebraMap _ _)) (by
      rw [baseChange, map_variableChange, e, WeierstrassCurve.map_map]
      unfold V
      rw [WeierstrassCurve.map_map, Subsingleton.elim (RingHom.comp _ _) (RingHom.comp _ _)])
  rw [lp, WeierstrassCurve.localPolynomial, ite_eq_left hg, he, res_card,
    VC.point_card_congr PadicInt.residueField]
  unfold V EC.curveTrace
  rw [WeierstrassCurve.map_map, WeierstrassCurve.map_map,
    Subsingleton.elim (RingHom.comp _ _) (Int.castRingHom _)]


theorem exists_env (hec : EC.Existence) (E : WeierstrassCurve ℚ) [E.IsElliptic]
    (r : ℕ) (hr : (r : Cardinal) ≤ pointRank E) :
    ∃ e : EC.Env, (r = 0 ∨ (r = e.r ∧ e.Untwisted)) ∧
      ∀ᶠ p in cofinite, Nice E p (e.angle p) ∧
        ∃ a : ℤ, 2 * Real.sqrt p.val * Real.cos (e.angle p) = a := by
  obtain ⟨W,hW,c,hc⟩ := exists_short E
  have hle : (r : Cardinal) ≤ pointRank (W.map (Int.castRingHom ℚ)) := by
    rwa [← hc, pointRank, (VC.equiv E c).toIntLinearEquiv.rank_eq]
  obtain ⟨P,hP⟩ := Module.le_rank_iff.mp hle
  obtain ⟨e,he⟩ := hec W hW r P hP
  refine ⟨e,he.rank_or,?_⟩
  have hcof : ∀ᶠ p in cofinite, p ∉ e.bad :=
    e.bad.finite_toSet.subset (fun _ h => not_not.mp h)
  filter_upwards [eventually_lp hW.2.2.2 c hc, hcof] with p hp hp'
  refine ⟨fun s => ?_, _, he.cos p hp'⟩
  rw [he.cos p hp', den, hp]
  rw [Polynomial.eval₂_add, Polynomial.eval₂_sub, Polynomial.eval₂_mul, Polynomial.eval₂_C]
  simp [Polynomial.eval₂_mul]

end OAI.NumberTheory.RankCircuits.HW
