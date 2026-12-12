module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ModularInvariant
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.QuasiSpec
public import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Weierstrass
import OAI.NumberTheory.Transcendence.MixedTate.Elliptic.Quasis
import OAI.NumberTheory.Transcendence.Exponential.ME.Invariant
import OAI.NumberTheory.Transcendence.Exponential.ME.Test
import OAI.NumberTheory.Transcendence.Fields.Core
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Local analytic branches of elliptic periods

The period and quasiperiod table along analytic Weierstrass coefficients
satisfies a first-order matrix differential equation. Its entries recover
the period ratio and the first two derivatives of the modular invariant.
At `j = 0` the recovery also uses the third derivative.

The lattice uniformization gives local analytic lifts of the coefficients.
Ramanujan's equations yield the connection matrix, and the transformation
of the weight-two Eisenstein series gives the recovery at elliptic points.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open UpperHalfPlane MixedTate.Elliptic Matrix Filter Topology

local notation "Mat" => Matrix (Fin 2) (Fin 2) ℂ

@[expose] public section

/-- The connection on a period-quasiperiod table for varying Weierstrass coefficients. -/
def ellipticPeriodConnectionMatrix (a b da db : ℂ) : Mat :=
  let u := (-(a^2)*da+18*b*db)/(4*disc a b)
  let v := (-18*b*da+12*a*db)/(4*disc a b)
  !![u,-v; a*v/12,-u]

/-- Periods, ratio, determinant, and exact field recovery for a normalized table. -/
structure IsEllipticPeriodTable (a b : ℂ) (τ : ℍ) (T : Mat) : Prop where
  hj : invariant a b = j τ
  periods : ∃ (L : _root_.PeriodPair) (q : Fin 2 → ℂ), L.g₂ = a ∧ L.g₃ = b ∧
    Quasis L q ∧ T = quasiTable L q
  ratio : T 0 1 = τ * T 0 0
  det : T.det = -tatePeriod
  field (F : IntermediateField ℚ ℂ) : IsAlgClosed F → tatePeriod ∈ F → a ∈ F → b ∈ F →
    ((∀ i k, T i k ∈ F) ↔ (τ : ℂ) ∈ F ∧ j' τ ∈ F ∧ j'' τ ∈ F ∧ (j τ = 0 → j''' τ ∈ F))

/-- Local analytic branches with a prescribed period ratio and connection. -/
structure EllipticPeriodBranchTheory : Prop where
  exists_periodTable {a b : ℂ → ℂ} {x : ℂ} (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hd : disc (a x) (b x) ≠ 0) (τ : ℍ) (hj : invariant (a x) (b x) = j τ) :
    ∃ T : ℂ → Mat, IsEllipticPeriodTable (a x) (b x) τ (T x) ∧ ∀ᶠ y in 𝓝 x,
      (∃ t, IsEllipticPeriodTable (a y) (b y) t (T y)) ∧
      ∀ i k, HasDerivAt (fun z => T z i k)
        ((ellipticPeriodConnectionMatrix (a y) (b y) (deriv a y) (deriv b y) * T y) i k) y

end

local notation "θ" => tatePeriod
local notation:max "P" t:max => (PeriodPair.g₂ (stdPair t))
local notation:max "Q" t:max => (PeriodPair.g₃ (stdPair t))
local notation:max "Δ" t:max => (MixedTate.Elliptic.disc (P t) (Q t))

variable {τ : ℍ}

/-! ### Jet formulas -/

private lemma hasDerivAt_quasiperiod (τ : ℍ) :
    HasDerivAt (fun z => eta (ofComplex z))
      ((P τ / 12 - eta τ ^ 2) / θ) τ := by
  simp_rw [eta_E2]
  convert! ((Exponential.ME.Modular.hasDerivAt_E2 τ).const_mul (-(θ ^ 2))).div_const 12 using 1
  rw [std_g₂, ← tatePeriod]
  field_simp
  ring

private lemma j'_eq_invariants (τ : ℍ) :
    j' τ = 31104 * (P τ ^ 2 * Q τ) / Δ τ / θ := by
  rw [Exponential.ME.Modular.j'_eq, std_disc, std_g₂, std_g₃, ← tatePeriod]
  field_simp
  ring

private def normalizedSecondDerivative (τ : ℍ) : ℂ :=
  31104 * (12 * Q τ ^ 2 + P τ ^ 3 / 3 - 2 * eta τ * P τ * Q τ) / Δ τ / θ ^ 2

private lemma differentiableAt_normalizedSecondDerivative (τ : ℍ) : DifferentiableAt ℂ (normalizedSecondDerivative ∘ ofComplex) (τ : ℂ) := by
  have hp := (deriv_g₂ τ).differentiableAt
  have hq := (deriv_g₃ τ).differentiableAt
  have he := (hasDerivAt_quasiperiod τ).differentiableAt
  have g := (((hq.pow 2).const_mul 12).add ((hp.pow 3).div_const 3)).sub
    (((he.const_mul 2).mul hp).mul hq)
  exact ((g.const_mul 31104).div (dsdisc τ).differentiableAt
    (by simpa using disc_ne (stdPair τ))).div_const _

private lemma j''_eq_invariants (τ : ℍ) : j'' τ = P τ * normalizedSecondDerivative τ := by
  unfold j''
  simp_rw [Function.comp_def, j'_eq_invariants]
  have hn := disc_ne (stdPair τ)
  refine (HasDerivAt.deriv ?_)
  convert! (((((deriv_g₂ τ).pow 2).mul (deriv_g₃ τ)).const_mul 31104).div
    (dsdisc τ) (by simpa)).div_const θ using 1
  norm_num
  unfold normalizedSecondDerivative d₂ d₃
  field_simp
  ring

private lemma invariants_not_both_zero (hp : P τ = 0) (hq : Q τ = 0) : False :=
  disc_ne (stdPair τ) (by simp [MixedTate.Elliptic.disc, hp, hq])

private lemma j''_eq_of_g₃_eq_zero (hq : Q τ = 0) : j'' τ = 10368 * P τ / θ ^ 2 := by
  have hp : P τ ≠ 0 := (invariants_not_both_zero · hq)
  rw [j''_eq_invariants, normalizedSecondDerivative, MixedTate.Elliptic.disc, hq]
  field_simp
  ring

private lemma j'''_eq_of_g₂_eq_zero (hp : P τ = 0) : j''' τ = -82944 * Q τ / θ ^ 3 := by
  unfold j'''
  simp_rw [Function.comp_def, j''_eq_invariants]
  refine ((deriv_g₂ τ).mul (differentiableAt_normalizedSecondDerivative τ).hasDerivAt).deriv.trans ?_
  rw [Function.comp_apply, ofComplex_apply, hp, zero_mul, add_zero,
    d₂, normalizedSecondDerivative, MixedTate.Elliptic.disc, hp]
  have hq : Q τ ≠ 0 := invariants_not_both_zero hp
  field_simp
  ring

/-! ### The field of j-jets

In fact for a field containing `θ, τ`, no algebraic closedness
needed: the indicated j-jets (including j itself) generate the same
field as `P, Q, eta`. For `eta` at the elliptic points use the E₂
transformation law.
-/

variable {F : IntermediateField ℚ ℂ}

private def modularDerivativesInField (τ : ℍ) (F : IntermediateField ℚ ℂ) : Prop :=
  j' τ ∈ F ∧ j'' τ ∈ F ∧ (j τ = 0 → j''' τ ∈ F)

private lemma disc_mem {a b : ℂ} (ha : a ∈ F) (hb : b ∈ F) : disc a b ∈ F :=
  sub_mem (pow_mem ha _) (mul_mem (ofNat_mem ..) (pow_mem hb _))

private lemma modularDerivativesInField_of_invariants (hθ : θ ∈ F) (hp : P τ ∈ F) (hq : Q τ ∈ F) (he : eta τ ∈ F) :
    modularDerivativesInField τ F := by
  have hd : Δ τ ∈ F := disc_mem hp hq
  refine ⟨?_, ?_, fun hj => ?_⟩
  · rw [j'_eq_invariants]
    exact div_mem (div_mem (mul_mem (ofNat_mem ..) (mul_mem (pow_mem hp _) hq)) hd) hθ
  · rw [j''_eq_invariants, normalizedSecondDerivative]
    exact mul_mem hp (div_mem (div_mem (mul_mem (ofNat_mem ..) (sub_mem
      (add_mem (mul_mem (ofNat_mem ..) (pow_mem hq _)) (div_mem (pow_mem hp _) (ofNat_mem ..)))
      (mul_mem (mul_mem (mul_mem (ofNat_mem ..) he) hp) hq))) hd) (pow_mem hθ _))
  · have zp : P τ = 0 := by_contra fun np => j_ne np hj
    rw [j'''_eq_of_g₂_eq_zero zp]
    exact div_mem (mul_mem (neg_mem (ofNat_mem ..)) hq) (pow_mem hθ _)

private lemma exists_nontrivial_latticeScaling (h : P τ = 0 ∨ Q τ = 0) :
    ∃ t : ℂ, t ^ 2 ≠ 1 ∧ LatticeScale (stdPair τ) (stdPair τ) t := by
  rcases h with hp|hq
  · obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 6
    exact ⟨t, ht.pow_ne_one_of_pos_of_lt (by decide) (by decide), .of_coeffs
      (ht.ne_zero (by decide)) (by rw [hp, zero_div]) (by rw [ht.pow_eq_one, div_one])⟩
  · obtain ⟨t, ht⟩ := HasEnoughRootsOfUnity.exists_primitiveRoot ℂ 4
    exact ⟨t, ht.pow_ne_one_of_pos_of_lt (by decide) (by decide), .of_coeffs
      (ht.ne_zero (by decide)) (by rw [ht.pow_eq_one, div_one]) (by rw [hq, zero_div])⟩

private lemma quasiperiod_mem_of_vanishing_invariant (hθ : θ ∈ F) (hτ : (τ : ℂ) ∈ F) (h : P τ = 0 ∨ Q τ = 0) :
    eta τ ∈ F := by
  obtain ⟨t, nt, s⟩ := exists_nontrivial_latticeScaling h
  obtain ⟨γ, e, den⟩ := s.modular
  have ht : t ∈ F := by
    rw [← den, denom_SL]
    exact add_mem (mul_mem (intCast_mem ..) hτ) (intCast_mem ..)
  have ht' : EisensteinSeries.E2 τ = 12 * θ⁻¹ * (γ 1 0 : ℂ) * t / (1 - t^2) := by
    have h := Exponential.ME.Modular.transform_E2 γ τ
    rw [e, den, ← tatePeriod] at h
    apply (eq_div_iff (sub_ne_zero.mpr nt.symm)).mpr
    linear_combination h
  rw [eta_E2, ht']
  exact div_mem (mul_mem (neg_mem (pow_mem hθ _)) (div_mem
    (mul_mem (mul_mem (mul_mem (ofNat_mem ..) (inv_mem hθ)) (intCast_mem ..)) ht)
    (sub_mem (one_mem _) (pow_mem ht _)))) (ofNat_mem ..)

private lemma invariants_mem_of_modularDerivativesInField (hθ : θ ∈ F) (hτ : (τ : ℂ) ∈ F) (hj : j τ ∈ F) (h : modularDerivativesInField τ F) :
    P τ ∈ F ∧ Q τ ∈ F ∧ eta τ ∈ F := by
  obtain ⟨h₁, h₂, h₃⟩ := h
  by_cases hp : P τ = 0
  · have z : j τ = 0 := (j_pairJ τ).trans ((invariant_zero (disc_ne _)).mpr hp)
    refine ⟨hp.symm ▸ zero_mem _, ?_, quasiperiod_mem_of_vanishing_invariant hθ hτ (.inl hp)⟩
    rw [show Q τ = j''' τ * θ ^ 3 / (-82944) by rw [j'''_eq_of_g₂_eq_zero hp]; field_simp]
    exact div_mem (mul_mem (h₃ z) (pow_mem hθ _)) (neg_mem (ofNat_mem ..))
  by_cases hq : Q τ = 0
  · refine ⟨?_, hq.symm ▸ zero_mem _, quasiperiod_mem_of_vanishing_invariant hθ hτ (.inr hq)⟩
    rw [show P τ = j'' τ * θ ^ 2 / 10368 by rw [j''_eq_of_g₃_eq_zero hq]; field_simp]
    exact div_mem (mul_mem h₂ (pow_mem hθ _)) (ofNat_mem ..)
  have r : Q τ / P τ ∈ F := by
    have : Q τ / P τ = j' τ * θ / (j τ * 18) := by
      rw [j'_formula hp]; field_simp [j_ne hp]
    rw [this]
    exact div_mem (mul_mem h₁ hθ) (mul_mem hj (ofNat_mem ..))
  have s : Q τ ^ 2 / P τ ^ 3 ∈ F := by
    have : Q τ ^ 2 / P τ ^ 3 = (j τ - 1728) / (27 * j τ) := by
      rw [j_pairJ, pairJ, MixedTate.Elliptic.invariant]
      have := disc_ne (stdPair τ)
      field_simp
      unfold MixedTate.Elliptic.disc
      ring
    rw [this]
    exact div_mem (sub_mem hj (ofNat_mem ..)) (mul_mem (ofNat_mem ..) hj)
  have p : P τ ∈ F := by
    rw [show P τ = (Q τ / P τ)^2 / (Q τ ^ 2 / P τ ^ 3) by field_simp]
    exact div_mem (pow_mem r _) s
  have q : Q τ ∈ F := (div_mul_cancel₀ (Q τ) hp) ▸ mul_mem r p
  refine ⟨p, q, ?_⟩
  have : eta τ = (12 * Q τ / P τ + P τ ^ 2 / (3 * Q τ) - j'' τ / j' τ * θ) / 2 := by
    rw [j''_formula hp hq, mul_div_cancel_left₀ _ (j'_ne hp hq), div_mul_cancel₀ _ tatePeriod_ne_zero]
    ring
  rw [this]
  exact div_mem (sub_mem (add_mem (div_mem (mul_mem (ofNat_mem ..) q) p)
    (div_mem (pow_mem p _) (mul_mem (ofNat_mem ..) q)))
    (mul_mem (div_mem h₂ h₁) hθ)) (ofNat_mem ..)

/-! ### The explicit scaledPeriodTable -/

open Matrix

private def scaledPeriodTable (τ : ℍ) (w : ℂ) : Mat :=
  !![w, τ * w; eta τ / w, (τ * eta τ - θ) / w]

variable {w : ℂ}

private lemma scaledPeriodTable_mem_iff (hw : w ≠ 0) (hθ : θ ∈ F) :
    (∀ i k, scaledPeriodTable τ w i k ∈ F) ↔ w ∈ F ∧ (τ : ℂ) ∈ F ∧ eta τ ∈ F := by
  constructor
  · intro h
    refine ⟨h 0 0, ?_, ?_⟩
    · rw [← mul_div_cancel_right₀ (τ : ℂ) hw]
      exact div_mem (h 0 1) (h 0 0)
    · rw [← div_mul_cancel₀ (eta τ) hw]
      exact mul_mem (h 1 0) (h 0 0)
  · rintro ⟨hw', hτ, he⟩ i k
    fin_cases i <;> fin_cases k
    · exact hw'
    · exact mul_mem hτ hw'
    · exact div_mem he hw'
    · exact div_mem (sub_mem (mul_mem hτ he) hθ) hw'

private lemma isEllipticPeriodTable_scaledPeriodTable (τ : ℍ) (hw : w ≠ 0) :
    IsEllipticPeriodTable (weave τ w).1 (weave τ w).2 τ (scaledPeriodTable τ w) := by
  let L : _root_.PeriodPair := {
    ω₁ := w
    ω₂ := τ * w
    indep := by
      rw [LinearIndependent.pair_symm_iff, mul_comm]
      simpa [scalePair] using (scalePair (stdPair τ) w hw).indep }
  have pos : 0 < (L.ω₂ / L.ω₁).im := by
    change 0 < ((τ : ℂ) * w / w).im
    rw [mul_div_cancel_right₀ _ hw]
    exact τ.im_pos
  have orient : L.ω₂ = Width.orient L (τ * L.ω₁) := by
    rw [Width.orient, ite_eq_left pos]
  have q := Width.shifts_spec orient
  have teq : scaledPeriodTable τ w = quasiTable L (Width.shifts τ L) := by
    rw [scaledPeriodTable, quasiTable, Width.shifts, Width.orient, ite_eq_left pos, sub_div, mul_div_assoc]
    rfl
  have hj : invariant (weave τ w).1 (weave τ w).2 = j τ := by
    rw [weave_apply, j_pairJ]
    exact invariant_scale hw
  refine ⟨hj, ?_, rfl, ?_, ?_⟩
  · rw [weave_apply]
    exact ⟨L, _, (Width.scale orient).g₂, (Width.scale orient).g₃, q, teq⟩
  · rw [teq, Width.legendre orient q, ite_eq_left pos]
  intro F _ hθ ha hb
  rw [scaledPeriodTable_mem_iff hw hθ]
  change _ ↔ _ ∧ modularDerivativesInField τ F
  constructor
  · rintro ⟨hw', hτ, he⟩
    rw [weave_apply] at ha hb
    refine ⟨hτ, modularDerivativesInField_of_invariants hθ ?_ ?_ he⟩
    · rw [← div_mul_cancel₀ (P τ) (pow_ne_zero 4 hw)]
      exact mul_mem ha (pow_mem hw' _)
    · rw [← div_mul_cancel₀ (Q τ) (pow_ne_zero 6 hw)]
      exact mul_mem hb (pow_mem hw' _)
  · rintro ⟨hτ, hjets⟩
    have hd := disc_mem ha hb
    have hj' : j τ ∈ F := hj ▸ (div_mem (mul_mem (ofNat_mem ..) (pow_mem ha 3)) hd)
    obtain ⟨hp, hq, he⟩ := invariants_mem_of_modularDerivativesInField hθ hτ hj' hjets
    refine ⟨?_, hτ, he⟩
    have eq : w^12 = Δ τ / MixedTate.Elliptic.disc (weave τ w).1 (weave τ w).2 := by
      rw [weave_disc, div_div_eq_mul_div, mul_div_cancel_left₀ _ (disc_ne _)]
    rw [← IntermediateField.isAlgebraic_iff_mem]
    apply IsAlgebraic.of_pow (by decide : 0 < 12)
    rw [IntermediateField.isAlgebraic_iff_mem, eq]
    exact div_mem (disc_mem hp hq) hd

/-! ### Connection -/

private lemma ellipticPeriodConnectionMatrix_weave (τ : ℍ) (hw : w ≠ 0) (dτ dw : ℂ) :
    let a := (weave τ w).1
    let b := (weave τ w).2
    let da := (weaveD τ w (dτ, dw)).1
    let db := (weaveD τ w (dτ, dw)).2
    let u := dw / w + eta τ * dτ / θ
    let v := w ^ 2 * dτ / θ
    ellipticPeriodConnectionMatrix a b da db = !![u, -v; a*v/12, -u] := by
  intro a b da db u v
  have h : 4 * disc a b ≠ 0 := mul_ne_zero (by norm_num) (weave_disc_ne τ hw)
  have hu : (-(a^2)*da+18*b*db)/(4*disc a b) = u := by
    apply (div_eq_iff h).mpr
    unfold a b da db u disc
    rw [weave_apply, show (dτ, dw) = dτ • ((1, 0) : ℂ × ℂ) + dw • ((0, 1) : ℂ × ℂ)
        by ext <;> simp, map_add, map_smul, map_smul, weaveD_left τ hw, weaveD_right τ hw]
    simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, d₂, d₃]
    field_simp
    ring
  have hv : (-18*b*da+12*a*db)/(4*disc a b) = v := by
    apply (div_eq_iff h).mpr
    have beta : 2*a*db - 3*b*da = 2/(3*θ) * disc a b * w^2 * dτ :=
      weaveD_beta τ hw _
    unfold v
    linear_combination 6*beta
  unfold ellipticPeriodConnectionMatrix
  rw [hu, hv]

variable {a b w : ℂ → ℂ} {t : ℂ → ℍ} {x dt dw : ℂ}

private lemma hasDerivAt_scaledPeriodTable
    (ht : HasDerivAt (fun z => (t z : ℂ)) dt x) (hw : HasDerivAt w dw x)
    (hn : w x ≠ 0)
    (eq : (fun z => (a z, b z)) =ᶠ[𝓝 x] fun z => weave (t z) (w z))
    (i k : Fin 2) :
    HasDerivAt (fun z => scaledPeriodTable (t z) (w z) i k)
      ((ellipticPeriodConnectionMatrix (a x) (b x) (deriv a x) (deriv b x) * scaledPeriodTable (t x) (w x)) i k) x := by
  have e := eq.eq_of_nhds
  have d : HasDerivAt (fun z => (a z, b z)) (weaveD (t x) (w x) (dt, dw)) x :=
    (((weave_ana (t x) hn).differentiableAt.hasFDerivAt.comp_hasDerivAt
      (f := fun z => ((t z : ℂ), w z)) x (ht.prodMk hw))).congr_of_eventuallyEq eq
  have de : HasDerivAt (fun z => eta (t z)) (((P (t x) / 12 - eta (t x) ^ 2) / θ)*dt) x := by
    simpa [Function.comp_def] using (hasDerivAt_quasiperiod (t x)).comp (h := fun z => (t z : ℂ)) x ht
  have a' : a x = _ := congrArg Prod.fst e
  have b' : b x = _ := congrArg Prod.snd e
  have da : deriv a x = (weaveD (t x) (w x) (dt, dw)).1 :=
    ((ContinuousLinearMap.fst ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x d).deriv
  have db : deriv b x = (weaveD (t x) (w x) (dt, dw)).2 :=
    ((ContinuousLinearMap.snd ℂ ℂ ℂ).hasFDerivAt.comp_hasDerivAt x d).deriv
  rw [a', b', da, db, ellipticPeriodConnectionMatrix_weave _ hn, weave_apply, mul_apply, Fin.sum_univ_two]
  fin_cases i <;> fin_cases k <;> dsimp [scaledPeriodTable]
  · convert! hw using 1
    field_simp
    ring
  · convert! ht.mul hw using 1
    field_simp
    ring
  · convert! de.div hw hn using 1
    field_simp
    ring
  · convert! ((ht.mul de).sub_const θ).div hw hn using 1
    simp only [Pi.mul_apply]
    field_simp
    ring

/-! ### Branch -/

/-- Lift the coefficient germ with the prescribed value of the period ratio. -/
private lemma exists_analytic_lattice_lift
    (ha : AnalyticAt ℂ a x) (hb : AnalyticAt ℂ b x)
    (hd : disc (a x) (b x) ≠ 0)
    (hj : invariant (a x) (b x) = j τ) :
    ∃ (t : ℂ → ℍ) (w : ℂ → ℂ), t x = τ ∧ w x ≠ 0 ∧
      AnalyticAt ℂ (fun z => (t z : ℂ)) x ∧ AnalyticAt ℂ w x ∧
      (fun z => (a z, b z)) =ᶠ[𝓝 x] fun z => weave (t z) (w z) := by
  obtain ⟨v, hv, ea, eb⟩ :=
    scale_of_invariant (disc_ne _) hd (hj.trans (j_pairJ τ)).symm
  let u z := (a z, b z)
  have hu : AnalyticAt ℂ u x := ha.prod hb
  have e : weave τ v = u x := by rw [weave_apply, ← ea, ← eb]
  obtain ⟨g, hg, l, r⟩ := (weave_iso τ hv).exists_inverse
  dsimp at hg r
  rw [e] at hg r
  have h : g (u x) = ((τ:ℂ), v) := by rw [← e]; exact l.eq_of_nhds
  let p z := (g (u z)).1
  let t z := ofComplex (p z)
  let w z := (g (u z)).2
  have px : p x = τ := congrArg Prod.fst h
  have hp : AnalyticAt ℂ p x := analyticAt_fst.comp (hg.analyticAt.comp hu)
  have eq : p =ᶠ[𝓝 x] fun z => (t z : ℂ) := by
    have tt : Tendsto p (𝓝 x) (𝓝 (τ:ℂ)) := by rw [← px]; exact hp.continuousAt
    filter_upwards [tt.eventually (nearby_tau τ)] with z hz
    obtain ⟨_, hz⟩ := hz
    simp [t, hz]
  refine ⟨t, w, by simp [t, px], by simpa [w, h], hp.congr eq,
    analyticAt_snd.comp (hg.analyticAt.comp hu), ?_⟩
  filter_upwards [eq, hu.continuousAt.eventually r] with z he hr
  rw [← he]
  exact hr.symm

public theorem ellipticPeriodBranchTheory : EllipticPeriodBranchTheory where
  exists_periodTable {a b x} ha hb hd τ hj := by
    obtain ⟨t, w, rfl, hn, ht, hw, eq⟩ := exists_analytic_lattice_lift ha hb hd hj
    have valid : ∀ᶠ y in 𝓝 x,
        IsEllipticPeriodTable (a y) (b y) (t y) (scaledPeriodTable (t y) (w y)) := by
      filter_upwards [eq, hw.continuousAt.eventually_ne hn] with y he hy
      have h := isEllipticPeriodTable_scaledPeriodTable (t y) hy
      rw [← he] at h
      exact h
    refine ⟨fun y => scaledPeriodTable (t y) (w y), valid.self_of_nhds, ?_⟩
    filter_upwards [valid, hw.continuousAt.eventually_ne hn, ht.eventually_analyticAt,
      hw.eventually_analyticAt, eventually_eventually_nhds.mpr eq] with y hv hy ht hw he
    exact ⟨⟨_, hv⟩, hasDerivAt_scaledPeriodTable ht.differentiableAt.hasDerivAt hw.differentiableAt.hasDerivAt hy he⟩

end OAI.NumberTheory.Transcendence.IteratedPeriods
