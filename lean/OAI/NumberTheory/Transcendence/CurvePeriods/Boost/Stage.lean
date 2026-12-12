module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Boost.Spec
public import OAI.NumberTheory.Transcendence.CurvePeriods.Jets.Spec
import OAI.NumberTheory.Transcendence.CurvePeriods.Core.Growth
public import OAI.NumberTheory.Transcendence.CurvePeriods.Core.PumpBound
import OAI.NumberTheory.Transcendence.Arith.Place.Budget
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Logs

/-!
# A stage of propagation by the product formula

The arithmetic heart of dual boosting. We pass from an integral
polynomial detected by a high jet to a conjugate with a not-too-small
low-view coefficient whose charge is favorable. See `Stage.propagate`. Also prepare
such stages and budgets asymptotically via the jet estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Boost

open NumberField OAI.NumberTheory.Transcendence.Arith MvPolynomial Pace
open Real (exp)
open scoped OAI.NumberTheory.Transcendence.MvPolynomialNorm

variable {K : Type} [Field K] [NumberField K] {i : RootI K}
  {n : Type} [Fintype n] [DecidableEq n]
  {cmp : Comparison K n} {S : Marks K}

/-- Integral transition to rational finite-test coordinates, viewed
as a matrix from base variables to variables in the finite-test chart.
A scalar is allowed to clear denominators. -/
structure FinAdj (D : KeyData i cmp S) (lo : ℕ) (R : ℝ)
    (p : S.finite) (J : Matrix n n K) (c : K) : Prop where
  integral j k : IsIntegral ℤ (J j k)
  cancels : J * (c • D.finiteTest p) = 1
  scale : p.val.abv c ≤ exp R
  compat v : RespectsWeight (D.wt (S.fin p))
    (D.Low lo (v, S.fin p) * J.map (i.embedding v))
  bound v j k : ‖(D.Low lo (v, S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R

structure Bounds (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) : Prop where
  lo_pos : 0 < lo
  one_le : 1 ≤ R
  kappa : D.κ ≤ R
  card : (Fintype.card n : ℝ) ≤ R
  big : D.A ≤ R / 2
  abswt u j : |D.wt u j| ≤ R / 2
  high j : ∑ k, ‖D.High hi j k‖ ≤ exp R
  low t j k : ‖(D.Low lo t)⁻¹ j k‖ ≤ exp R
  finite (p : S.finite) : ∃ J c, FinAdj D lo R p J c

section Bounds

open Filter

private lemma eventually_finAdj (D : KeyData i cmp S) (lo : ℕ) (p : S.finite) :
    ∀ᶠ R : ℝ in atTop, ∃ J c, FinAdj D lo R p J c := by
  let M := D.finiteTest p
  obtain ⟨b, hb, _, h⟩ := Place.exists_denominator
    (fun jk : n × n => M⁻¹ jk.1 jk.2) (Set.finite_range _)
  let J := (b : K) • M⁻¹
  let c := (b : K)⁻¹
  have hscale : ∀ᶠ R in atTop, p.val.abv c ≤ exp R :=
    Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hbound : ∀ᶠ R in atTop, ∀ v j k,
      ‖(D.Low lo (v, S.fin p) * J.map (i.embedding v)) j k‖ ≤ exp R := by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  filter_upwards [hscale, hbound] with R hs hd
  refine ⟨J, c, fun j k => h (j, k), ?_, hs, ?_, hd⟩
  · let := (D.unit_finiteTest p).invertible
    change ((b : K) • M⁻¹) * ((b : K)⁻¹ • M) = _
    rw [smul_mul_assoc, mul_smul_comm, smul_inv_smul₀ (by exact_mod_cast hb.ne'),
      Matrix.inv_mul_of_invertible]
  · intro v
    have : J.map (i.embedding v) = (b : ℂ) • (M.map (i.embedding v))⁻¹ := by
      rw [← map_matrix_inv]
      ext; simp [J]
    rw [this, mul_smul_comm]
    exact (D.Low_compat lo v p).smul _

lemma eventually_bounds (D : KeyData i cmp S) (hi : ℕ) {lo : ℕ} (hlo : 0 < lo) :
    ∀ᶠ R : ℝ in atTop, Bounds D hi lo R := by
  have hw : ∀ᶠ R : ℝ in atTop, ∀ u j, |D.wt u j| ≤ R / 2 := by
    simp only [eventually_all]
    intro u j
    filter_upwards [eventually_ge_atTop (2 * |D.wt u j|)] with R h
    linarith
  have hh : ∀ᶠ R in atTop, ∀ j, ∑ k, ‖D.High hi j k‖ ≤ exp R :=
    eventually_all.mpr fun j => Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hl : ∀ᶠ R in atTop, ∀ t j k, ‖(D.Low lo t)⁻¹ j k‖ ≤ exp R := by
    simp only [eventually_all]; intros
    exact Real.tendsto_exp_atTop.eventually (eventually_ge_atTop _)
  have hf : ∀ᶠ R in atTop, ∀ p, ∃ J c, FinAdj D lo R p J c :=
    eventually_all.mpr (eventually_finAdj D lo)
  filter_upwards [eventually_ge_atTop (1 : ℝ), eventually_ge_atTop D.κ,
      eventually_ge_atTop (Fintype.card n : ℝ), eventually_ge_atTop (2 * D.A),
      hw, hh, hl, hf]
    with R h1 hk hc hA hw hh hl hf
  exact ⟨hlo, h1, hk, hc, by linarith only [hA], hw, hh, hl, hf⟩

end Bounds

/-- Vanishing by the product formula; orientation at infinity suffices. -/
private lemma vanish {x : qbar} {a : ℝ} (ha : a < 0)
    (ha' : ∀ σ : qbar →+* ℂ, RootI.Good σ → ‖σ x‖ ≤ exp a)
    (hf : ∀ v : Emb qbar, v.base ≠ none → v.abv x ≤ 1) :
    x = 0 := by
  by_contra hx
  apply not_le.mpr ha
  rw [← Emb.product_formula x, ← Emb.mean_arch (K := ↥qbar) a]
  refine Emb.mean_mono (Emb.light_log x) (Emb.light_arch a) fun v => ?_
  rw [Real.log_le_iff_le_exp (v.abv.pos hx), Emb.arch]
  split
  · rename_i hv
    obtain ⟨base, σ⟩ := v
    change base = none at hv
    subst base
    by_cases hσ : RootI.Good σ
    · exact ha' σ hσ
    · have h := ha' _ (RootI.good_conj hσ)
      rw [RingHom.comp_apply, Complex.norm_conj] at h
      exact h
  · rw [Real.exp_zero]
    exact hf v ‹_›

variable {D : KeyData i cmp S} {hi lo : ℕ} {R : ℝ} {L : ℕ}

/--
A stage at which the high jet is located: `d` is its exponent, `G`
the total weighted mass in the block. Ordinary degree is negligible there.
-/
structure Stage (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) (p : Pace L)
    (X : Samples L → Matrix n n K) (e : n ↪ Lane L)
    (d : Vars L →₀ ℕ) (G : ℝ) : Prop extends Bounds D hi lo R where
  sample j : D.Sample (p.w j) (X j)
  mass : blockMass e p.w d = G
  pos : 0 < G
  deg : R * d.degree ≤ D.κ / 64 * G
  last : R * laneMass p.w d (e D.k) ≤ D.κ / 16 * G

variable {p : Pace L} {X : Samples L → Matrix n n K} {e : n ↪ Lane L}
  {d : Vars L →₀ ℕ} {G : ℝ}

namespace Stage

variable (st : Stage D hi lo R p X e d G)
include st

lemma Rpos : 0 < R := zero_lt_one.trans_le st.one_le

lemma kGpos : 0 < D.κ * G := mul_pos D.κ_pos st.pos

lemma kG_le : D.κ * G ≤ R * G := mul_le_mul_of_nonneg_right st.kappa st.pos.le

lemma cost :
    (R + 2 * Fintype.card n) * selectedDegree e d ≤ (3 / 64) * D.κ * G := by
  have h := mul_le_mul
    (show R + 2 * Fintype.card n ≤ 3 * R by linarith only [st.card])
    (Nat.cast_le.mpr (selectedDegree_le e d)) (Nat.cast_nonneg _) (by linarith only [st.Rpos])
  linarith only [h, st.deg]

/-- Cost bound for taking an individual coefficient after a change of chart,
or the high jet after moving from the base variables. -/
lemma operator_bound {M : Samples L → Matrix n n ℂ}
    (hM : ∀ j a b, ‖M j a b‖ ≤ exp (R + R * p.w j))
    {b : Vars L →₀ ℕ} (hb : SameGrade e d b)
    {f : MvPolynomial (Vars L) ℂ} {C : ℝ} (hf : damp R f ≤ exp C) :
    ‖coeff b (pump e M f)‖ ≤ exp (C + 2 * R * G) := by
  refine (norm_coeff_pump_of_damp e p.w hM hf b).trans (Real.exp_le_exp.mpr ?_)
  rw [← hb.blockMass_eq, st.mass, ← hb.degree_eq, ← hb.selectedDegree_eq]
  linarith only [st.deg, st.cost, st.kG_le, st.kGpos]

lemma high_entries (j : Samples L) (a b : n) :
    ‖((X j).map (i.embedding D.star)) a b‖ ≤ exp (R + R * p.w j) := by
  rw [Matrix.map_apply, i.norm_embedding]
  refine ((st.sample j).bound (S.inf D.star) a b).trans (Real.exp_le_exp.mpr ?_)
  have hAR : D.A ≤ R := by linarith only [st.big, st.Rpos]
  exact (mul_le_mul_of_nonneg_right hAR (Nat.cast_nonneg _)).trans
    (le_add_of_nonneg_left st.Rpos.le)

lemma low_entries (t : InfinitePlace K × S) (j : Samples L) (a b : n) :
    ‖(D.Low lo t)⁻¹ a b‖ ≤ exp (R + R * p.w j) :=
  (st.low t a b).trans (Real.exp_le_exp.mpr
    (le_add_of_nonneg_right (mul_nonneg st.Rpos.le (Nat.cast_nonneg _))))

/-- Local decay at a marked place, given small coefficients through
half the target slope. -/
private lemma decay {F : Type} [Field F] (v : AbsoluteValue F ℝ)
    (u : S) {M : Samples L → Matrix n n F}
    (hM : ∀ j a b, v (M j a b) ≤ exp R * ‖D.eval i u (X j) a b‖)
    {f : MvPolynomial (Vars L) F}
    (hf : ∀ a, SameGrade e d a → v (coeff a f) ≤ exp (D.κ / 4 * G))
    (htiny : ∀ a, SameGrade e d a → charge e p.w (D.wt u) a ≤ D.κ / 2 * G →
      v (coeff a f) ≤ exp (-2 * R * G)) :
    v (coeff d (pump e M f)) ≤ exp (-D.κ / 8 * G) := by
  let χ (b : n) := if b = D.k then R else 0
  have hentry j a b : v (M j a b) ≤ exp (R + (χ b - D.wt u a) * p.w j) := by
    rw [Real.exp_add]
    refine (hM ..).trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
    by_cases h : b = D.k
    · have : D.A ≤ χ b - D.wt u a := by
        simp only [χ, h, ↓reduceIte]
        linarith only [st.big, (abs_le.mp (st.abswt u a)).2]
      exact ((st.sample j).eval_le u a b).trans
        (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right this (Nat.cast_nonneg _)))
    · simpa [χ, h] using (st.sample j).small u a b h
  have hcoeff a (ha : SameGrade e d a) :
      v (coeff a f) ≤ exp (-D.κ / 4 * G + charge e p.w (D.wt u) a) := by
    by_cases h : charge e p.w (D.wt u) a ≤ D.κ / 2 * G
    · have hwt (j : n) : -R ≤ D.wt u j := by
        linarith only [(abs_le.mp (st.abswt u j)).1, st.Rpos]
      have hl := charge_mono e p.w hwt a
      rw [charge_const, ← ha.blockMass_eq, st.mass] at hl
      exact (htiny a ha h).trans
        (Real.exp_le_exp.mpr (by linarith only [hl, st.kG_le, st.kGpos]))
    · exact (hf a ha).trans (Real.exp_le_exp.mpr (by linarith only [h]))
  refine (abv_coeff_pump_charge e v p.w (D.wt u) χ hentry
    (fun a _ ha _ => hcoeff a ha.symm)).trans (Real.exp_le_exp.mpr ?_)
  unfold χ
  rw [charge_ite]
  linarith only [st.cost, st.last, st.kGpos]

/-- Factor an arbitrary change from base coordinates via low coordinates. -/
lemma via_low (t : InfinitePlace K × S) (M : Samples L → Matrix n n ℂ)
    (f : MvPolynomial (Vars L) ℂ) :
    pump e M f =
      pump e (fun j => D.Low lo t * M j)
        (pump e (fun _ => (D.Low lo t)⁻¹) f) := by
  let := (D.unit_Low st.lo_pos t).invertible
  rw [pump_pump]
  congr 2
  funext j
  rw [Pi.mul_apply, ← mul_assoc, Matrix.inv_mul_of_invertible, one_mul]

variable {P : MvPolynomial (Vars L) qbar}
  (hint : ∀ a, IsIntegral ℤ (coeff a P))
  (hhouse : ∀ σ : qbar →+* ℂ, damp R (map σ P) ≤ exp (D.κ / 8 * G))
  (htiny : ∀ σ t, D.views σ t → ∀ a,
    SameGrade e d a → charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G →
      ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ ≤ exp (-2 * R * G))

include hhouse htiny in
private lemma decay_arch (σ : qbar →+* ℂ) (hσ : RootI.Good σ) :
    ‖σ (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P))‖ ≤
      exp (-D.κ / 8 * G) := by
  let v := i.move D.star σ
  let t := (v, S.inf v)
  rw [← coeff_map, map_pump, st.via_low t]
  refine st.decay (NormedField.toAbsoluteValue ℂ) (S.inf v) ?_ ?_
    (htiny σ t ⟨hσ, rfl⟩)
  · intro j a b
    have hmap : ((X j).map (i.embedQ D.star)).map σ = (X j).map (i.embedding v) := by
      rw [i.embedding_move _ hσ]; rfl
    rw [hmap, D.norm_eval_inf, KeyData.Low, smul_mul_assoc, Matrix.smul_apply]
    change ‖(lo : ℂ)⁻¹ • _‖ ≤ _
    rw [norm_smul, norm_inv, Complex.norm_natCast]
    have h1 : (1 : ℝ) ≤ lo := by exact_mod_cast st.lo_pos
    exact mul_le_mul_of_nonneg_right
      ((inv_le_one_of_one_le₀ h1).trans (Real.one_le_exp st.Rpos.le)) (norm_nonneg _)
  · intro a ha
    have hM (j : Samples L) z b : ‖(D.Low lo t)⁻¹ z b‖ ≤ exp (R + 0 * p.w j) := by
      simpa using st.low t z b
    refine (norm_coeff_pump_of_damp e p.w hM (hhouse σ) a).trans (Real.exp_le_exp.mpr ?_)
    rw [← ha.degree_eq, ← ha.selectedDegree_eq]
    linarith only [st.deg, st.cost, st.kGpos]

include htiny

/-- At a finite marked place, switch to the integral matrix J.
All the relevant low-charge coefficients vanish exactly: they are
integral, and at every infinite place they can be built from low-view
coefficients that are assumed tiny. -/
private lemma vanish_finite {u : S.finite} {J : Matrix n n K} {c : K}
    (hj : FinAdj D lo R u J c)
    (a : Vars L →₀ ℕ) (ha : SameGrade e d a)
    (hw : charge e p.w (D.wt (S.fin u)) a ≤ D.κ / 2 * G)
    (haint : IsIntegral ℤ (coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P))) :
    coeff a (pump e (fun _ => J.map (i.embedQ D.star)) P) = 0 := by
  apply vanish (a := -(D.κ * G)) (neg_neg_of_pos st.kGpos) _
    (fun v hv => abv_le_one_of_isIntegral (v.isNonarchimedean hv) haint)
  intro σ hσ
  let v := i.move D.star σ
  let t := (v, S.fin u)
  have hmap : (J.map (i.embedQ D.star)).map σ = J.map (i.embedding v) := by
    rw [i.embedding_move _ hσ]; rfl
  rw [← coeff_map, map_pump]
  simp only [hmap]
  rw [st.via_low t]
  refine (abv_coeff_pump_fixed e (NormedField.toAbsoluteValue ℂ)
    (B := -2 * R * G) (fun _ => hj.bound v) ?_).trans (Real.exp_le_exp.mpr ?_)
  · intro b _ hb hne
    have hq := charge_eq_of_pump_monomial e _ p.w (D.wt (S.fin u))
      (fun _ _ _ h => hj.compat v h) hne
    exact htiny σ t ⟨hσ, rfl⟩ b (ha.trans hb.symm) (hq.le.trans hw)
  · rw [← ha.selectedDegree_eq]
    linarith only [st.cost, st.kG_le, st.kGpos]

include hint

private lemma decay_finite (v : Emb qbar) (hv : v.base ≠ none)
    (u : S.finite)
    (habv : ∀ x, v.abv (i.embedQ D.star x) = u.val.abv x) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤
      exp (-D.κ / 8 * G) := by
  obtain ⟨J, c, hj⟩ := st.finite u
  let τ := i.embedQ D.star
  let M (j : Samples L) := ((c • D.finiteTest u) * X j).map τ
  have hM (j : Samples L) (a b : n) :
      v.abv (M j a b) ≤ exp R * ‖D.eval i (S.fin u) (X j) a b‖ := by
    unfold M
    rw [smul_mul_assoc, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      habv, map_mul, D.norm_eval_fin]
    exact mul_le_mul_of_nonneg_right hj.scale (u.val.abv.nonneg _)
  have hprod : (fun _ => J.map τ) * M = (fun j => (X j).map τ) := by
    funext j
    unfold M
    rw [Pi.mul_apply, ← Matrix.map_mul, ← mul_assoc, hj.cancels, one_mul]
  have hJint : ∀ a, IsIntegral ℤ (coeff a (pump e (fun _ => J.map τ) P)) :=
    pump_mem_coeffsSubring e (fun _ => J.map τ)
      (s := (integralClosure ℤ (↥qbar)).toSubring)
      (fun _ a b => (hj.integral a b).map τ.toIntAlgHom) hint
  rw [← hprod, ← pump_pump]
  refine st.decay v.abv (S.fin u) hM ?_ ?_
  · intro a _
    exact (abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hJint a)).trans
      (Real.one_le_exp (by linarith only [st.kGpos]))
  · intro a ha hw
    rw [st.vanish_finite htiny hj a ha hw (hJint a), map_zero]
    exact (Real.exp_pos _).le

private lemma decay_nonarch (v : Emb qbar) (hv : v.base ≠ none) :
    v.abv (coeff d (pump e (fun j => (X j).map (i.embedQ D.star)) P)) ≤ 1 := by
  let τ := i.embedQ D.star
  let w := (v.comap τ).place
  have habv x : v.abv (τ x) = w.abv x := by simp [w]
  by_cases hw : w ∈ S
  · have hbase : w.base ≠ none := by simpa [w] using hv
    cases he : w with
    | inf _ =>
      rw [he] at hbase
      exact (hbase rfl).elim
    | fin u =>
      rw [he] at hw habv
      exact (st.decay_finite hint htiny v hv ⟨u, hw⟩ habv).trans
        (Real.exp_le_one_iff.mpr (by linarith only [st.kGpos]))
  · let A : Subring (↥qbar) :=
      { carrier := {x | v.abv x ≤ 1}
        zero_mem' := show v.abv 0 ≤ 1 by simp
        one_mem' := show v.abv 1 ≤ 1 by simp
        add_mem' := fun {_ _} h g => (v.isNonarchimedean hv ..).trans (max_le h g)
        neg_mem' := fun {x} h => (v.abv.map_neg x).le.trans h
        mul_mem' := fun {x y} h g =>
          (map_mul v.abv x y).le.trans ((mul_le_of_le_one_left (v.abv.nonneg _) h).trans g) }
    exact pump_mem_coeffsSubring e (fun j => (X j).map τ) (s := A)
      (fun j a b => (habv _).le.trans ((st.sample j).integral hw a b))
      (fun a => abv_le_one_of_isIntegral (v.isNonarchimedean hv) (hint a)) d

omit htiny
include hhouse

/--
Propagation. An integral base polynomial obeying a small height budget
(in a fixed damped norm) which does not vanish on the high jet has
a favorable low-view coefficient at least exponentially large
(in the sense of not **smaller** than a fixed negative exponential
in the block mass).

If not, the coefficient at the jet itself would be forced to vanish:
it is integral outside the marked places, and exponentially small
at the marked places by `decay`, using additionally `vanish_finite`
at the finite ones.
-/
theorem propagate
    (hne : coeff d (pump e (fun j => (X j).map (i.embedding D.star))
      (map (algebraMap qbar ℂ) P)) ≠ 0) :
    ∃ σ t, D.views σ t ∧ ∃ a, SameGrade e d a ∧
      charge e p.w (D.wt t.2) a ≤ D.κ / 2 * G ∧
      exp (-2 * R * G) ≤
        ‖coeff a (pump e (fun _ => (D.Low lo t)⁻¹) (map σ P))‖ := by
  by_contra! h
  apply hne
  have hneg : -D.κ / 8 * G < 0 := by linarith only [st.kGpos]
  have he := vanish hneg (st.decay_arch hhouse
      (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
    (st.decay_nonarch hint (fun σ t hv a ha hw => (h σ t hv a ha hw).le))
  have hh := congrArg (algebraMap qbar ℂ) he
  rw [map_zero, ← coeff_map, map_pump] at hh
  exact hh

end Stage

/-! ## Preparing stages -/

open Filter

/-- Budgets for a step. -/
structure Active (D : KeyData i cmp S) (hi lo : ℕ) (R : ℝ) (p : Pace L)
    (X : Samples L → Matrix n n K) (e : n ↪ Lane L)
    (d : Vars L →₀ ℕ) (G : ℝ) (k : ℕ) : Prop extends Stage D hi lo R p X e d G where
  budget_one : 1 ≤ budget p
  budget_le : budget p ≤ height p
  vars : (Fintype.card (Vars L) : ℝ) ≤ height p
  small : height p * k ≤ D.κ / 64 * G
  saving : 100 * R * G < precision p * (k / (2 * (m L : ℝ)))

structure Ready (D : KeyData i cmp S) (hi lo : ℕ) (p : Pace L)
    (X : Samples L → Matrix n n K) : Prop where
  budget_one : 1 ≤ budget p
  start (e : n ↪ Lane L) {k : ℕ} (hk : 0 < k) {β : Vars L →₀ ℕ}
    (hmin : lam L ^ 2 * k * p.N ≤ blockMass e p.w β)
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N)
    (f : MvPolynomial (Vars L) ℂ) (hne : coeff β f ≠ 0)
    (hint : f ∈ coeffsSubring _ ⊥)
    (hb : ‖f‖ ≤ exp (4 * budget p * k)) :
    ∃ R d G, Active D hi lo R p X e d G k ∧ SameGrade e β d ∧
      exp (-R * G) ≤ ‖coeff d (pump e (fun j => D.HighX hi (X j)) f)‖

private lemma eventually_light (L : ℕ) {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ p in fast L, b * p.light ≤ a * p.N := by
  have ht := tendsto_natCast_atTop_atTop (R := ℝ).comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop (b / a))] with p hp
  change b / a ≤ p.T at hp
  calc
    _ ≤ (a * p.T) * p.light :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀' ha).mp hp) p.light_pos.le
    _ = _ := by rw [mul_assoc, mul_comm (p.T : ℝ), p.light_mul]

private lemma w_le_light (p : Pace L) (j : Samples L) :
    (p.w j : ℝ) ≤ p.light := by
  rw [Pace.light, le_div_iff₀ (by exact_mod_cast p.T_pos), ← p.wD j]
  exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (p.T_le_D j)) (Nat.cast_nonneg _)

private lemma ordinary_degree (p : Pace L) {β : Vars L →₀ ℕ} {k : ℕ}
    (hmax : ∑ l, laneMass p.w β l ≤ (m L : ℝ)^2 * k * p.N) :
    (β.degree : ℝ) ≤ (m L : ℝ)^2 * k * p.light := by
  rw [Pace.light, ← mul_div_assoc, le_div_iff₀ (by exact_mod_cast p.T_pos)]
  refine le_trans ?_ hmax
  rw [Finsupp.degree_eq_sum, Fintype.sum_prod_type, mul_comm]
  simp only [Nat.cast_sum, Finset.mul_sum]
  exact Finset.sum_le_sum fun l _ => Finset.sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (p.T_le_w j)) (Nat.cast_nonneg _)

omit [DecidableEq n] in
private lemma block_le_total (e : n ↪ Lane L) (p : Pace L) (β : Vars L →₀ ℕ) :
    blockMass e p.w β ≤ ∑ l, laneMass p.w β l := by
  rw [sum_eq_block_add_off e]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => laneMass_nonneg ..)

private lemma saving {k : ℕ} (hk : 0 < k) (hR : 0 ≤ R) (hm : 200 * R < (m L : ℝ)^7)
    (hG : G ≤ (m L : ℝ)^2 * k * p.N) :
    100 * R * G < precision p * (k / (2 * (m L : ℝ))) := by
  have hm0 : 0 < (m L : ℝ) := by exact_mod_cast m_pos L
  have hN : 0 < (p.N : ℝ) := by exact_mod_cast p.N_pos
  rw [precision, ← mul_div_assoc, lt_div_iff₀ (by positivity)]
  calc
    _ ≤ 100 * R * ((m L : ℝ)^2 * k * p.N) * (2 * m L) := by gcongr
    _ = 200 * R * ((m L : ℝ)^3 * k * p.N) := by ring
    _ < (m L : ℝ)^7 * ((m L : ℝ)^3 * k * p.N) :=
      mul_lt_mul_of_pos_right hm (by positivity)
    _ = _ := by ring

/-- Asymptotically, one can locate high jets in valid stages for any
probe power and block in the allowed budget. -/
theorem eventually_ready [JetEstimate] (D : KeyData i cmp S)
    {hi lo : ℕ} (hhi : 0 < hi) (hlo : 0 < lo) :
    ∀ᶠ L in atTop, ∀ᶠ p in fast L, ∀ X,
      (∀ j, D.Sample (p.w j) (X j)) → Ready D hi lo p X := by
  obtain ⟨C, _, hjet⟩ := JetEstimate.detect D hi hhi
  obtain ⟨R, bounds, hC⟩ := ((eventually_bounds D hi hlo).and (eventually_ge_atTop C)).exists
  have hR : 0 < R := zero_lt_one.trans_le bounds.one_le
  have hκ := D.κ_pos
  have hm : ∀ᶠ L in atTop, 200 * R < (m L : ℝ)^7 :=
    ((tendsto_pow_atTop (n := 7) (by decide)).comp
      (tendsto_natCast_atTop_atTop.comp tendsto_m)).eventually (eventually_gt_atTop _)
  filter_upwards [eventually_ge_atTop 1, hm,
    tendsto_lam.eventually (ge_mem_nhds (show 0 < D.κ / 64 by positivity))]
    with L hL hm hsmall
  change lam L ≤ D.κ / 64 at hsmall
  let δ := (D.κ / 16) / R
  obtain ⟨c, hc, _, B, hB, test⟩ := hjet (m L) δ (by unfold δ; positivity)
  have hlam := lam_pos L
  have ht := tendsto_natCast_atTop_atTop (R := ℝ) |>.comp (tendsto_T L)
  filter_upwards [ht.eventually (eventually_ge_atTop B),
    eventually_light L (pow_pos hlam 3) (L^100),
    eventually_light L (pow_pos hlam 3) (Fintype.card (Vars L)),
    eventually_light L (pow_pos hlam 2) B,
    eventually_light L (mul_pos hc (pow_pos hlam 2)) (4 * L^100),
    eventually_light L (mul_pos (show 0 < D.κ / 64 by positivity) (pow_pos hlam 2))
      (R * (m L : ℝ)^2)]
    with p hT hbudget hvars hlight hc' hdeg X hX
  change B ≤ p.T at hT
  have hb : 1 ≤ budget p :=
    one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by exact_mod_cast hL)) p.light_ge_one
  refine ⟨hb, ?_⟩
  intro e k hk β hmin hmax f hne hint hf
  let G := blockMass e p.w β
  change _ ≤ G at hmin
  have hk' : 1 ≤ (k : ℝ) := by exact_mod_cast hk
  have hN : 0 < (p.N : ℝ) := by exact_mod_cast p.N_pos
  have hG : 0 < G := lt_of_lt_of_le (by positivity) hmin
  have hlight' : B * p.light ≤ G := by
    refine hlight.trans (le_trans ?_ hmin)
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_right (by positivity) hk') hN.le
  have hsmallprobe : 4 * budget p * k ≤ c * G := by
    calc
      _ = 4 * (L : ℝ)^100 * p.light * k := by rw [budget, ← mul_assoc]
      _ ≤ c * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hc' (Nat.cast_nonneg _)
      _ = c * (lam L ^ 2 * k * p.N) := by ring
      _ ≤ _ := by gcongr
  have sep (j k : Samples L) (hjk : j < k) : B * p.w j ≤ (p.w k : ℝ) :=
    (mul_le_mul_of_nonneg_right hT (Nat.cast_nonneg _)).trans (by exact_mod_cast p.sep hjk)
  have hB0 : 0 ≤ B := zero_le_one.trans hB
  obtain ⟨d, hd, hlast, hcoef⟩ := test p.w X hX
    (fun j => hT.trans (Nat.cast_le.mpr (p.T_le_w j))) sep e β G rfl
    ((le_mul_of_one_le_right hB0 p.light_ge_one).trans hlight')
    (fun j => (mul_le_mul_of_nonneg_left (w_le_light p j) hB0).trans hlight')
    f hne
    (fun a => by simpa [eq_comm] using Subring.mem_bot.mp (mem_coeffsSubring.mp hint a))
    (fun a => (norm_coeff_le a f).trans (hf.trans (Real.exp_le_exp.mpr hsmallprobe)))
  refine ⟨R, d, G, ?_, hd, (Real.exp_le_exp.mpr
    (mul_le_mul_of_nonneg_right (neg_le_neg hC) hG.le)).trans hcoef⟩
  refine
    { toBounds := bounds
      sample := hX
      mass := (hd.blockMass_eq p.w).symm
      pos := hG
      deg := ?_
      last := ?_
      budget_one := hb
      budget_le := hbudget
      vars := (le_mul_of_one_le_right (Nat.cast_nonneg _) p.light_ge_one).trans hvars
      small := ?_
      saving := saving hk hR.le hm ((block_le_total ..).trans hmax) }
  · rw [← hd.degree_eq]
    calc
      _ ≤ R * ((m L : ℝ)^2 * k * p.light) :=
        mul_le_mul_of_nonneg_left (ordinary_degree p hmax) hR.le
      _ = R * (m L : ℝ)^2 * p.light * k := by ring
      _ ≤ D.κ / 64 * lam L ^ 2 * p.N * k :=
        mul_le_mul_of_nonneg_right hdeg (Nat.cast_nonneg _)
      _ = D.κ / 64 * (lam L ^ 2 * k * p.N) := by ring
      _ ≤ _ := by gcongr
  · refine (mul_le_mul_of_nonneg_left hlast hR.le).trans ?_
    rw [← mul_assoc]
    rw [show R * δ = D.κ / 16 from mul_div_cancel₀ _ hR.ne']
  · calc
      _ = lam L * (lam L ^ 2 * k * p.N) := by unfold height; ring
      _ ≤ _ := by gcongr

end OAI.NumberTheory.Transcendence.CurvePeriods.Boost
