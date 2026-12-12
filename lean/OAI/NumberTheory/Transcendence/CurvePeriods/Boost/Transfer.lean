module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Spec
import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Stage
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid
import OAI.NumberTheory.Transcendence.Tensor.Dual.SplitPowerEval

/-!
# One-step dual boosting

Taylor coefficients against the probe function can be transferred
through small displacements at a small cost to the order of nonvanishing,
as in the local split-power argument. Here we have nonvanishing **at a
specified jet**, to be maintained through the displacement. The key
arithmetic step `Stage.propagate` then moves to a conjugate, low-price
coefficient in a low chart; one final displacement cuts a descendant.

This completes the boost step of paper 6 in a dual form, assuming the
jet estimate.

Guide to the proof (see `Spec` for the statement).
Keep the integral probe fixed. A "split" below is a Taylor coefficient
`splitDot` of the probe at a polynomial tuple along a direction.
`Goal` asks for nonvanishing in a descendant, i.e., after returning to
chart coordinates at some low model and taking an admissible coefficient,
with order increase at most `k / m`.

* `Ready.works`: find a stage by `JetEstimate` applied to a split with
  integral inputs (more precisely a coefficient in the parameters).
  This gives quantitative nonvanishing after the high substitution and
  application of the stage's jet functional.
* `of_family`: specialize the parameters to roots of unity retaining
  this lower bound. Work now in base coordinates.
* `of_deform`: move to an approximable tuple on the deformation,
  retaining the jet bound (again by Fourier filtering). Move to the
  arithmetic approximant by `displace`, retaining at least nonvanishing
  and allowing order increase at most `k / (2m)`.
* `of_arith`: replace the direction also with an arithmetic direction.
  Now the split is an arithmetic polynomial of controlled height,
  detected by the jet. Propagate (`via_den`, using the product formula)
  to quantitatively detect a conjugate of the split by an admissible
  coefficient functional in a low chart.
* `of_low`: second displacement to a low model; conclude `Goal`.
-/

noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Tensor.Dual
open Real (exp)

variable {L : ℕ} {p : Pace L}
  {I : Type} [Fintype I] {k : ℕ} {f : (Fin k → I) → ℤ}

section Estimates

variable {R : Type} [CommRing R]

open Finset

private lemma mem_splitDot {A E : I → R} {S : Subring R}
    (ha : ∀ z, A z ∈ S) (he : ∀ z, E z ∈ S) (j : ℕ) :
    splitDot f j A E ∈ S := by
  rw [splitDot_sum]
  refine S.sum_mem fun i _ => S.mul_mem (intCast_mem S _) ?_
  rw [splitPower_sum]
  exact S.sum_mem fun _ _ => S.mul_mem (S.prod_mem fun _ _ => he _) (S.prod_mem fun _ _ => ha _)

variable {v : RingSeminorm R}

private lemma bound_mul {x y : R} {a b : ℝ}
    (hx : v x ≤ exp a) (hy : v y ≤ exp b) :
    v (x * y) ≤ exp (a + b) := by
  rw [Real.exp_add]
  exact (map_mul_le_mul ..).trans (mul_le_mul hx hy (apply_nonneg ..) (Real.exp_pos _).le)

private lemma bound_sum {J : Type} {s : Finset J} {g : J → R} {a b : ℝ}
    (hs : (s.card : ℝ) ≤ exp a) (h : ∀ j ∈ s, v (g j) ≤ exp b) :
    v (∑ j ∈ s, g j) ≤ exp (a + b) := by
  refine ((MvPolynomial.map_sum_le_sum ..).trans (sum_le_sum h)).trans ?_
  rw [sum_const, nsmul_eq_mul, Real.exp_add]
  exact mul_le_mul_of_nonneg_right hs (Real.exp_pos _).le

private lemma bound_prod {J : Type} (hv : v 1 = 1) {g : J → R} {a : ℝ}
    (h : ∀ j, v (g j) ≤ exp a) (s : Finset J) :
    v (∏ j ∈ s, g j) ≤ exp (a * s.card) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [hv]
  | @insert j s hj ih =>
    rw [prod_insert hj, card_insert_of_notMem hj, Nat.cast_add, Nat.cast_one,
      add_comm _ (1 : ℝ), mul_add, mul_one]
    exact bound_mul (h j) ih

private lemma bound_cast (hv : v 1 = 1) (z : ℤ) :
    v z ≤ |(z : ℝ)| := by
  let := v.toSeminormedRing
  have : ‖(1 : R)‖ = 1 := hv
  change ‖(z : R)‖ ≤ _
  simpa [this, Int.norm_eq_abs] using norm_zsmul_le z (1 : R)

private lemma two_le_exp {a : ℝ} (ha : 1 ≤ a) : 2 ≤ exp a := by
  linarith only [Real.add_one_le_exp a, ha]

private lemma SmallProbe.estimate (hf : SmallProbe p f)
    (hv : v 1 = 1) {a : ℝ} (ha : 1 ≤ a) (hb : budget p ≤ a)
    {A E : I → R} (hA : ∀ z, v (A z) ≤ exp a) (hE : ∀ z, v (E z) ≤ exp a)
    (j : ℕ) :
    v (splitDot f j A E) ≤ exp (4 * a * k) := by
  have hc : ((univ : Finset (Fin k → I)).card : ℝ) ≤ exp (a * k) := by
    simpa [Fintype.card_fun, mul_comm a, Real.exp_nat_mul] using
      pow_le_pow_left₀ (Nat.cast_nonneg _) (hf.card.trans (Real.exp_le_exp.mpr hb)) k
  have hs : (((univ : Finset (Fin k)).powersetCard j).card : ℝ) ≤ exp (a * k) := by
    rw [card_powersetCard, card_univ, Fintype.card_fin, mul_comm, Real.exp_nat_mul]
    exact le_trans (by exact_mod_cast Nat.choose_le_two_pow k j)
      (pow_le_pow_left₀ (by norm_num) (two_le_exp ha) k)
  rw [splitDot_sum, show 4 * a * k = a*k + (a*k + (a*k + a*k)) by ring]
  refine bound_sum hc fun i _ => bound_mul ?_ ?_
  · exact ((bound_cast hv _).trans (hf.bound i)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hb (Nat.cast_nonneg _)))
  · rw [splitPower_sum_ite]
    refine bound_sum hs fun s _ => ?_
    have h (l : Fin k) : v (if l ∈ s then E (i l) else A (i l)) ≤ exp a := by
      split
      · exact hE _
      · exact hA _
    simpa using bound_prod hv h univ

end Estimates

section Shift

open Polynomial
variable {R : Type} [CommRing R] [Algebra ℂ R]

private lemma shift (J : R →ₗ[ℂ] ℂ) (j : ℕ) (A U E : I → R) :
    ∃ (h : ℕ) (t : ℂ), ‖t‖ = 1 ∧
      ‖J (splitDot f j (A + U) E)‖ ≤
        exp k * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖ := by
  let P (h : ℕ) := splitDot f h (C ∘ A) (C ∘ U + (X : R[X]) • (C ∘ E))
  obtain ⟨h, -, hmax⟩ := Finset.exists_max_image (Finset.range (k+1))
    (fun h => ‖J ((P h).coeff j)‖) (by simp)
  obtain ⟨t, ht, hroot⟩ := (P h).exists_root_norm_ge_coeff j J
  have he : evalRingHom (algebraMap ℂ R t) (P h) =
      splitDot f h A (U + algebraMap ℂ R t • E) := by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp
    rw [Algebra.smul_def, mul_comm]
  refine ⟨h, t, ht.norm_eq_one, ?_⟩
  rw [splitDot_translate, _root_.map_sum, ← he]
  refine (norm_sum_le_of_le _ hmax).trans ?_
  rw [Finset.sum_const, nsmul_eq_mul, Finset.card_range, Nat.cast_add, Nat.cast_one]
  exact mul_le_mul (Real.add_one_le_exp k) hroot (norm_nonneg _) (Real.exp_pos _).le

private lemma shift_scaled (J : R →ₗ[ℂ] ℂ) (j : ℕ) (A U E : I → R) (z : ℂ) :
    ∃ (h : ℕ) (t : ℂ), ‖t‖ = 1 ∧
      ‖z‖ ^ j * ‖J (splitDot f j (A + algebraMap ℂ R z • U) E)‖ ≤
        exp k * (‖z‖ ^ h * ‖J (splitDot f h A (U + algebraMap ℂ R t • E))‖) := by
  obtain ⟨h, t, ht, hle⟩ := shift (f := f) J j A (algebraMap ℂ R z • U) (algebraMap ℂ R z • E)
  rw [smul_comm _ _ E, ← smul_add] at hle
  simp only [splitDot_smul_right, ← _root_.map_pow, ← Algebra.smul_def,
    _root_.map_smul, norm_smul, norm_pow] at hle
  exact ⟨h, t, ht, hle⟩

end Shift

open MvPolynomial Pace
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

section Specialize

variable {A T : Type} [CommRing A] [Algebra ℂ A]

private lemma root_grid (P : MvPolynomial T A) (a : T →₀ ℕ) (J : A →ₗ[ℂ] ℂ) :
    ∃ q : T → qbar, (∀ t, IsOfFinOrder (q t)) ∧ ‖J (coeff a P)‖ ≤
      ‖J (eval (fun t => algebraMap ℂ A (q t : ℂ)) P)‖ := by
  obtain ⟨z, hz, h⟩ := P.exists_root_norm_ge_coeff a J
  have hq t : z t ∈ qbar := mem_algebraicClosure_iff.mpr
    ((isIntegral_root (hz t)).tower_top.isAlgebraic)
  refine ⟨fun t => ⟨z t, hq t⟩, fun t => ?_, h⟩
  obtain ⟨n, hn, he⟩ := (hz t).exists_pow_eq_one
  exact isOfFinOrder_iff_pow_eq_one.mpr ⟨n, hn, Subtype.ext he⟩

private lemma root_grid_ne (P : MvPolynomial T A) (J : A →ₗ[ℂ] ℂ)
    (y : T → ℂ) (hy : J (eval (fun t => algebraMap ℂ A (y t)) P) ≠ 0) :
    ∃ q : T → qbar, (∀ t, IsOfFinOrder (q t)) ∧
      J (eval (fun t => algebraMap ℂ A (q t : ℂ)) P) ≠ 0 := by
  obtain ⟨a, ha⟩ : ∃ a, J (coeff a P) ≠ 0 := by
    by_contra! h
    apply hy
    rw [P.as_sum, map_sum, map_sum]
    refine Finset.sum_eq_zero fun a _ => ?_
    rw [eval_monomial, Finsupp.prod]
    simp only [← map_pow, ← map_prod]
    rw [mul_comm, ← Algebra.smul_def, map_smul, h, smul_zero]
  obtain ⟨q, hq, h⟩ := root_grid P a J
  exact ⟨q, hq, norm_pos_iff.mp ((norm_pos_iff.mpr ha).trans_le h)⟩

/-- If a split probe is detected by the linear observation for an
arbitrary polynomial direction, one can specialize the coefficients
of that direction to roots of unity. -/
private lemma arith_direction {V : Type} (J : MvPolynomial V ℂ →ₗ[ℂ] ℂ)
    {H E : I → MvPolynomial V ℂ} {j : ℕ} (h : J (splitDot f j H E) ≠ 0) :
    ∃ W : I → MvPolynomial V qbar,
      (∀ z a, IsIntegral ℤ (coeff a (W z))) ∧
      (∀ (σ : qbar →+* ℂ) z a, ‖σ (coeff a (W z))‖ ≤ 1) ∧
      J (splitDot f j H (map (algebraMap qbar ℂ) ∘ W)) ≠ 0 := by
  classical
  let D (z : I) : MvPolynomial (I × (V →₀ ℕ)) (MvPolynomial V ℂ) :=
    ∑ a ∈ (E z).support, X (z, a) * C (monomial a 1)
  let P := splitDot f j (C ∘ H) D
  have evalP (u : I × (V →₀ ℕ) → ℂ) :
      eval (fun t => C (u t)) P =
        splitDot f j H (fun z => ∑ a ∈ (E z).support, monomial a (u (z, a))) := by
    unfold P
    rw [map_splitDot]
    congr 1 <;> funext <;> simp [D, C_mul_monomial]
  let y (t : I × (V →₀ ℕ)) := coeff t.2 (E t.1)
  have hy : J (eval (fun t => C (y t)) P) ≠ 0 := by
    rw [evalP]
    simpa only [y, ← as_sum] using h
  obtain ⟨q, hq, hne⟩ := root_grid_ne P J y hy
  let W (z : I) := ∑ a ∈ (E z).support, monomial a (q (z, a))
  have hc z a : coeff a (W z) = if a ∈ (E z).support then q (z, a) else 0 := by
    simp only [W, coeff_sum, coeff_monomial, Finset.sum_ite_eq']
  refine ⟨W, fun z a => ?_, fun σ z a => ?_, ?_⟩
  · rw [hc]
    split
    · exact isIntegral_root (hq _)
    · exact isIntegral_zero
  · rw [hc]
    split
    · exact (σ.toMonoidHom.isOfFinOrder (hq _)).norm_eq_one.le
    · simp
  · change J (eval (fun t => C (q t : ℂ)) P) ≠ 0 at hne
    rw [evalP (fun t => (q t : ℂ))] at hne
    simpa [Function.comp_def, W, map_monomial] using hne

end Specialize

variable {K : Type} [Field K] [NumberField K] {i : Arith.RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}
  {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ}
  {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

private abbrev Poly (L : ℕ) := MvPolynomial (Vars L) ℂ

private def observe (e : n ↪ Lane L) (M : Samples L → Matrix n n ℂ)
    (a : Vars L →₀ ℕ) : Poly L →ₗ[ℂ] ℂ :=
  (lcoeff ℂ a).comp (pump e M).toLinearMap

private lemma damp_one : damp R (1 : Poly L) = 1 := by
  simpa using damp_C (σ := Vars L) R (1 : ℂ)

private lemma precision_nonneg (p : Pace L) : 0 ≤ precision p := by
  unfold precision
  positivity

namespace Active

variable (s : Active D hi lo R p X e d G k)
include s

private lemma hone : 1 ≤ height p := s.budget_one.trans s.budget_le

private lemma double : exp (height p) ≤ exp (2 * height p) :=
  Real.exp_le_exp.mpr (by linarith only [s.hone])

private lemma double_plus : 1 + exp (height p) ≤ exp (2 * height p) := by
  rw [two_mul, Real.exp_add]
  have h := two_le_exp s.hone
  linarith only [h, mul_le_mul_of_nonneg_right h (Real.exp_pos (height p)).le]

/-- Perturb the direction at the normalized scale. -/
private lemma direction_bound (t : ℂ) (ht : ‖t‖ = 1)
    (z : ℂ) (hz : ‖z‖ = exp (-precision p))
    {u w : Poly L} (hu : ‖u‖ ≤ exp (-precision p))
    (hw : damp R w ≤ exp (height p)) :
    damp R (C z⁻¹ * u + C t * w) ≤ exp (2 * height p) := by
  refine le_trans ?_ s.double_plus
  refine (map_add_le_add ..).trans (add_le_add ((map_mul_le_mul ..).trans ?_)
    ((map_mul_le_mul ..).trans ?_))
  · rw [damp_C, norm_inv, hz, inv_mul_le_iff₀ (Real.exp_pos _), mul_one]
    exact (damp_le_norm s.Rpos.le _).trans hu
  · rw [damp_C, ht, one_mul]
    exact hw

/-- Cost comparison forces small order increase. -/
private lemma order_le (j h : ℕ) {M : ℝ}
    (hle : exp (-precision p) ^ j * exp (-3 * R * G) ≤
      exp k * (exp (-precision p) ^ h * M))
    (hb : M ≤ exp (4 * (2 * height p) * k + 2 * R * G)) :
    (h : ℝ) ≤ j + k / (2 * (m L : ℝ)) := by
  have hle' := hle.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by positivity)) (Real.exp_pos _).le)
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add,
    ← Real.exp_add, ← Real.exp_add, Real.exp_le_exp] at hle'
  have hk := le_mul_of_one_le_left (Nat.cast_nonneg k) s.hone
  by_contra! h
  linarith only [mul_le_mul_of_nonneg_left h.le (precision_nonneg p), hle', hk,
    s.small, s.saving, s.kG_le, s.kGpos]

/-- Retain detection under displacement. Scale the auxiliary variable
as well as the displacement to get gain from any large order jump. -/
private lemma displace (hf : SmallProbe p f)
    {M : Samples L → Matrix n n ℂ}
    (hM : ∀ l a b, ‖M l a b‖ ≤ exp (R + R * p.w l))
    {b : Vars L →₀ ℕ} (hb : SameGrade e d b)
    {j : ℕ} {A B E : I → Poly L}
    (hlarge : exp (-3 * R * G) ≤ ‖observe e M b (splitDot f j A E)‖)
    (hclose : ∀ i, ‖A i - B i‖ ≤ exp (-precision p))
    (hB : ∀ i, ‖B i‖ ≤ exp (2 * height p))
    (hE : ∀ i, damp R (E i) ≤ exp (height p)) :
    ∃ h E', observe e M b (splitDot f h B E') ≠ 0 ∧
      (h : ℝ) ≤ j + k / (2 * (m L : ℝ)) := by
  let z : ℂ := exp (-precision p)
  have hz : ‖z‖ = exp (-precision p) := Complex.norm_of_nonneg (Real.exp_pos _).le
  have hz0 : z ≠ 0 := by unfold z; exact_mod_cast (Real.exp_pos _).ne'
  let U := algebraMap ℂ (Poly L) z⁻¹ • (A - B)
  have hA : B + algebraMap ℂ (Poly L) z • U = A := by
    unfold U
    rw [smul_smul, ← map_mul, mul_inv_cancel₀ hz0, map_one, one_smul, add_sub_cancel]
  obtain ⟨h, t, ht, hle⟩ := shift_scaled (f := f) (observe e M b) j B U E z
  rw [hA, hz] at hle
  have hle' := (mul_le_mul_of_nonneg_left hlarge
    (pow_nonneg (Real.exp_pos _).le _)).trans hle
  refine ⟨h, U + algebraMap ℂ (Poly L) t • E, ?_, s.order_le _ _ hle' ?_⟩
  · intro h0
    rw [h0, norm_zero, mul_zero, mul_zero] at hle'
    exact not_lt_of_ge hle' (by positivity)
  · exact s.operator_bound hM hb (hf.estimate damp_one (by linarith only [s.hone])
      (by linarith only [s.hone, s.budget_le])
      (fun i => (damp_le_norm s.Rpos.le _).trans (hB i))
      (fun i => s.direction_bound t ht z hz (hclose i) (hE i)) h)

omit s in
private def Goal (_s : Active D hi lo R p X e d G k)
    (model : InfinitePlace K × S → (I → Poly L) → Prop)
    (f : (Fin k → I) → ℤ) (j : ℕ) : Prop :=
  ∃ t Y E' j' β',
    model t (fun z => pump e (fun _ => D.Low lo t) (Y z)) ∧
    coeff β' (splitDot f j' Y E') ≠ 0 ∧
    (j' : ℝ) ≤ j + k / (m L : ℝ) ∧
    SameGrade e d β' ∧
    charge e p.w (D.wt t.2) β' ≤ D.κ / 2 * G

omit s in
private def jet (_s : Active D hi lo R p X e d G k) : Poly L →ₗ[ℂ] ℂ :=
  observe e (fun l => (X l).map (i.embedding D.star)) d

omit s in
private def lowObs (_s : Active D hi lo R p X e d G k)
    (t : InfinitePlace K × S) (b : Vars L →₀ ℕ) : Poly L →ₗ[ℂ] ℂ :=
  observe e (fun _ => (D.Low lo t)⁻¹) b

private lemma via_den {P : MvPolynomial (Vars L) qbar} (den : qbar) (hd : den ≠ 0)
    (hd' : ∀ σ : qbar →+* ℂ, ‖σ den‖ ≤ exp (height p * k))
    (hint : ∀ a, IsIntegral ℤ (coeff a (C den * P)))
    (hb : ∀ σ : qbar →+* ℂ, damp R (map σ P) ≤ exp (4 * height p * k))
    (hne : s.jet (map (algebraMap qbar ℂ) P) ≠ 0) :
    ∃ σ t, D.views σ t ∧ ∃ b, SameGrade e d b ∧
      charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G ∧
      exp (-3 * R * G) ≤ ‖s.lowObs t b (map σ P)‖ := by
  have he (σ : qbar →+* ℂ) : map σ (C den * P) = σ den • map σ P := by
    rw [map_mul, map_C, Algebra.smul_def]
    rfl
  have hne' : s.jet (map (algebraMap qbar ℂ) (C den * P)) ≠ 0 := by
    rw [he, map_smul, smul_eq_mul]
    exact mul_ne_zero ((map_ne_zero _).mpr hd) hne
  have hb' (σ : qbar →+* ℂ) : damp R (map σ (C den * P)) ≤ exp (D.κ / 8 * G) := by
    rw [map_mul, map_C]
    have : damp R (C (σ den) : Poly L) ≤ exp (height p * k) :=
      (damp_C ..).le.trans (hd' σ)
    exact (bound_mul this (hb σ)).trans (Real.exp_le_exp.mpr
      (by linarith only [s.small, s.kGpos]))
  obtain ⟨σ, t, hv, b, hb, hc, h⟩ := s.propagate hint hb' hne'
  refine ⟨σ, t, hv, b, hb, hc, ?_⟩
  change _ ≤ ‖s.lowObs t b _‖ at h
  rw [he, map_smul, norm_smul] at h
  apply le_of_mul_le_mul_left _ (Real.exp_pos (height p * k))
  rw [← Real.exp_add]
  refine le_trans (Real.exp_le_exp.mpr ?_)
    (h.trans (mul_le_mul_of_nonneg_right (hd' σ) (norm_nonneg _)))
  linarith only [s.small, s.kGpos, s.kG_le]

variable {model : InfinitePlace K × S → (I → Poly L) → Prop}
  {T : I → Poly L} {den : qbar} {H : I → MvPolynomial (Vars L) qbar} {j h : ℕ}

private lemma of_low (hf : SmallProbe p f)
    (ha : ArithApprox D.views model (height p) (precision p) T den H)
    (hh : (h : ℝ) ≤ j + k / (2 * (m L : ℝ)))
    {σ t} (hv : D.views σ t) {b} (hb : SameGrade e d b)
    (hc : charge e p.w (D.wt t.2) b ≤ D.κ / 2 * G)
    {E : I → Poly L}
    (hlarge : exp (-3 * R * G) ≤
      ‖s.lowObs t b (splitDot f h (map σ ∘ H) E)‖)
    (hE : ∀ i, damp R (E i) ≤ exp (height p)) :
    s.Goal model f j := by
  obtain ⟨B, hm, he⟩ := ha.low σ t hv
  have hbnd z : ‖B z‖ ≤ exp (2 * height p) := by
    rw [← sub_add_cancel (B z) (map σ (H z))]
    refine ((norm_add_le ..).trans (add_le_add ?_ (ha.house σ z))).trans s.double_plus
    rw [norm_sub_rev]
    exact (he z).trans (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (precision_nonneg p)))
  obtain ⟨h', E', hne, hle⟩ := s.displace hf (s.low_entries t) hb hlarge he hbnd hE
  let φ : Poly L →+* Poly L := (pump e (fun _ => (D.Low lo t)⁻¹)).toRingHom
  refine ⟨t, φ ∘ B, φ ∘ E', h', b, ?_, ?_, ?_, hb, hc⟩
  · have hcancel : (fun z => pump e (fun _ => D.Low lo t) ((φ ∘ B) z)) = B := by
      funext z
      change pump _ _ (pump _ _ _) = _
      rw [pump_pump]
      refine Eq.trans ?_ (pump_one e (B z))
      congr 2
      let := (D.unit_Low s.lo_pos t).invertible
      funext l
      exact Matrix.inv_mul_of_invertible _
    rwa [hcancel]
  · rw [← map_splitDot]
    exact hne
  · rw [mul_comm 2, div_mul_eq_div_div] at hh hle
    linarith only [hh, hle]

private lemma of_arith (hf : SmallProbe p f)
    (ha : ArithApprox D.views model (height p) (precision p) T den H)
    (hh : (h : ℝ) ≤ j + k / (2 * (m L : ℝ))) {E : I → Poly L}
    (hne : s.jet (splitDot f h (map (algebraMap qbar ℂ) ∘ H) E) ≠ 0) :
    s.Goal model f j := by
  obtain ⟨W, hint, hc, hne⟩ := arith_direction s.jet hne
  have hw (σ : qbar →+* ℂ) (z : I) : damp R (map σ (W z)) ≤ exp (height p) := by
    refine (damp_le_exp_card s.one_le ?_).trans (Real.exp_le_exp.mpr s.vars)
    simpa only [coeff_map] using hc σ z
  have hb (σ : qbar →+* ℂ) :
      damp R (map σ (splitDot f h H W)) ≤ exp (4 * height p * k) := by
    rw [map_splitDot]
    exact hf.estimate damp_one s.hone s.budget_le
      (fun z => (damp_le_norm s.Rpos.le _).trans (ha.house σ z)) (hw σ) h
  have hi : ∀ a, IsIntegral ℤ (coeff a (C (den ^ (k-h)) * splitDot f h H W)) := by
    rw [map_pow, ← splitDot_smul_left]
    change splitDot _ _ _ _ ∈ coeffsSubring _ (integralClosure ℤ (↥qbar)).toSubring
    apply mem_splitDot _ hint
    intro z a
    rw [Pi.smul_apply, smul_eq_mul, coeff_C_mul_apply]
    exact ha.integral z a
  have hd (σ : qbar →+* ℂ) : ‖σ (den ^ (k-h))‖ ≤ exp (height p * k) := by
    rw [map_pow, norm_pow, mul_comm, Real.exp_nat_mul]
    exact (pow_le_pow_left₀ (norm_nonneg _) (ha.house_den σ) (k-h)).trans
      (pow_le_pow_right₀ (Real.one_le_exp (zero_le_one.trans s.hone)) (Nat.sub_le _ _))
  rw [← map_splitDot] at hne
  obtain ⟨σ, t, hv, b, hb, hc, hn⟩ := s.via_den _ (pow_ne_zero _ ha.ne) hd hi hb hne
  rw [map_splitDot] at hn
  exact s.of_low hf ha hh hv hb hc hn (hw σ)

private lemma of_deform (hf : SmallProbe p f)
    (hd : Deform D.views model (height p) (precision p) T)
    {E : I → Poly L} (hE : ∀ i, damp R (E i) ≤ exp (height p))
    (hlarge : exp (-R * G) ≤ ‖s.jet (splitDot f j T E)‖) :
    s.Goal model f j := by
  obtain ⟨curve, h0, ha⟩ := hd
  let val (x : Poly L) (z : I) := (curve z).eval x
  let P := splitDot f j curve (Polynomial.C ∘ E)
  have evalP x : P.eval x = splitDot f j (val x) E := by
    change Polynomial.evalRingHom x (splitDot _ _ _ _) = _
    rw [map_splitDot]
    congr 1
    funext; simp
  obtain ⟨z, hz, h⟩ := P.exists_root_norm_ge_coeff 0 s.jet
  rw [Polynomial.coeff_zero_eq_eval_zero, evalP, evalP, show val 0 = T from funext h0] at h
  obtain ⟨den, H, ha⟩ := ha z hz.norm_eq_one
  have hlarge' : exp (-3 * R * G) ≤ ‖s.jet (splitDot f j (val (C z)) E)‖ :=
    (Real.exp_le_exp.mpr (by linarith only [s.kGpos, s.kG_le])).trans (hlarge.trans h)
  let incl := algebraMap qbar ℂ
  have hc i : ‖val (C z) i - (map incl ∘ H) i‖ ≤ exp (-precision p) :=
    (norm_sub_rev ..).le.trans (ha.high i)
  obtain ⟨h, E', hne, hh⟩ := s.displace hf s.high_entries (.refl _ _) hlarge' hc
    (fun i => (ha.house _ i).trans s.double) hE
  exact s.of_arith hf ha hh hne

private lemma of_family (hf : SmallProbe p f) {Param : Type}
    {A E : I → MvPolynomial Param (Poly L)} (hE : SmallFamily p E)
    (hd : ∀ q : Param → qbar, (∀ a, IsOfFinOrder (q a)) →
      Deform D.views model (height p) (precision p)
        (fun z => pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (A z))))
    (a : Param →₀ ℕ)
    (hlarge : exp (-R * G) ≤ ‖coeff d (pump e (fun l => D.HighX hi (X l))
      (coeff a (splitDot f j A E)))‖) :
    s.Goal model f j := by
  obtain ⟨q, hq, h⟩ := root_grid (splitDot f j A E) a
    (observe e (fun l => D.HighX hi (X l)) d)
  let φ : MvPolynomial Param (Poly L) →+* Poly L :=
    (pump e (fun _ => D.High hi)).toRingHom.comp (eval (fun a => C (q a : ℂ)))
  have hd' : Deform D.views model (height p) (precision p) (φ ∘ A) := hd q hq
  apply s.of_deform hf hd' (E := φ ∘ E)
  · intro z
    refine (damp_pump_le e s.Rpos.le (fun _ => s.high) _).trans ?_
    refine (norm_eval_le ?_ _).trans ((hE.norm z).trans (Real.exp_le_exp.mpr s.budget_le))
    intro a
    exact (norm_C _).le.trans (hq a).norm_eq_one.le
  · rw [← map_splitDot]
    change _ ≤ ‖coeff d (pump e (fun l => (X l).map (i.embedding D.star))
      (pump e (fun _ => D.High hi) (eval (fun a => C (q a : ℂ)) (splitDot f j A E))))‖
    rw [pump_pump]
    exact hlarge.trans h

end Active

private theorem Ready.works (r : Ready D hi lo p X) : Works D hi lo p := by
  constructor
  intro e I _ k f hf Param A E hA hE model hd j β hmin hmax hne
  obtain ⟨a, ha⟩ := hne
  have hint : coeff a (splitDot f j A E) ∈ coeffsSubring _ ⊥ :=
    mem_coeffsSubring.mp (mem_splitDot hA.integer hE.integer j) a
  have hb : ‖splitDot f j A E‖ ≤ exp (4 * budget p * k) :=
    hf.estimate (v := SeminormedRing.toRingSeminorm (MvPolynomial Param (Poly L)))
      (by simp) r.budget_one le_rfl hA.norm hE.norm j
  obtain ⟨R, d, G, s, hs, h⟩ := r.start e hf.pos hmin hmax _ ha hint
    ((norm_coeff_le ..).trans hb)
  obtain ⟨t, Y, E', j', β', hm, hne, hj, hs', hc⟩ := s.of_family hf hE hd a h
  rw [hs.blockMass_eq, s.mass]
  exact ⟨t, Y, E', j', β', hm, hne, hj, hs.trans hs', hc⟩

public theorem Results.assemblyStep [JetEstimate] : Results := by
  constructor
  intro K _ _ i n _ _ cmp S D hi lo hhi hlo
  filter_upwards [eventually_ready D hhi hlo] with L h
  filter_upwards [h] with p h sample
  choose X hX using sample
  exact (h X hX).works

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
