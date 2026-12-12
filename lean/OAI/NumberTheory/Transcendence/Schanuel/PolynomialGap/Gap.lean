module

public import OAI.NumberTheory.Transcendence.Arith.Diophantine.Fixed

@[expose] public section
namespace OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap

open MvPolynomial OAI.NumberTheory.Transcendence.Arith Elim Real
open Dioph

variable {ι κ : Type}

abbrev Fits (d : ℝ) (P : MvPolynomial ι ℤ) := IntMvSize d d P

lemma Fits.inc {d D : ℝ} {P : MvPolynomial ι ℤ} (h : Fits d P) (l : d ≤ D) :
    Fits D P := h.mono l l

def Gap (a : ι → ℂ) (D M : ℝ) : Prop :=
  ∀ ⦃P⦄, P ≠ 0 → Fits D P → exp (-M) ≤ ‖aeval a P‖

def Cap (a : ι → ℂ) (D M : ℝ) : Prop :=
  ∀ ⦃P⦄, Fits D P → ‖aeval a P‖ ≤ exp M

variable {a : ι → ℂ} {D d M M' : ℝ}

lemma Gap.weaken (ha : Gap a D M) (hd : d ≤ D) (hm : M ≤ M') : Gap a d M' :=
  fun _ h f ↦ (exp_le_exp.mpr (neg_le_neg hm)).trans (ha h (f.inc hd))

lemma Gap.eval_ne (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits D P) :
    aeval a P ≠ 0 :=
  norm_pos_iff.mp ((exp_pos _).trans_le (ha h f))

lemma Gap.spec_ne (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits D P) :
    atTuple a P ≠ 0 := by
  have hn := Polynomial.leadingCoeff_ne_zero.mpr ((map_ne_zero_iff _ (optionEquivLeft ℤ ι).injective).mpr h)
  have h' := ha.eval_ne hn (f.optionCoeff _)
  rw [Polynomial.leadingCoeff, ← coeff_atTuple] at h'
  exact fun h ↦ h' (by rw [h, Polynomial.coeff_zero])

lemma Gap.leading (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits D P) :
    exp (-M) ≤ ‖(atTuple a P).leadingCoeff‖ := by
  have hn := Polynomial.leadingCoeff_ne_zero.mpr (ha.spec_ne h f)
  rw [Polynomial.leadingCoeff, coeff_atTuple] at hn ⊢
  exact ha (fun e ↦ hn (by rw [e, map_zero])) (f.optionCoeff _)

def Over (a : ι → ℂ) (d : ℝ) (z : ℂ) : Prop :=
  ∃ P, P ≠ 0 ∧ Fits d P ∧ (atTuple a P).eval z = 0

lemma Over.inc {z} (h : Over a d z) (hd : d ≤ D) : Over a D z :=
  h.imp fun _ r ↦ ⟨r.1, r.2.1.inc hd, r.2.2⟩

def cost (n : ℕ) := 12 ^ n * 7 + 1

lemma cost_pos (n : ℕ) : cost n ≠ 0 := Nat.succ_ne_zero _

/-- Conditions to transfer to n roots. -/
structure Gate (a : ι → ℂ) (D M d M' : ℝ) (n : ℕ) : Prop where
  gap : Gap a D M
  cap : Cap a D M
  m1 : 1 ≤ M
  size : (Nat.card ι : ℝ) + n + 2 ≤ d
  degree : d ^ cost n ≤ D
  loss : 3 ^ (n+1) * M ≤ M'

variable {n : ℕ}

lemma Gate.one (h : Gate a D M d M' n) : 1 ≤ d :=
  (one_le_two.trans (le_add_of_nonneg_left (by positivity))).trans h.size

lemma Gate.deg (h : Gate a D M d M' n) : d ≤ D :=
  (le_self_pow₀ h.one (cost_pos n)).trans h.degree

private lemma Gate.start [Finite ι] (h : Gate a D M d M' n) :
    Bi a (d ^ 12 ^ n) (d ^ 12 ^ n) (d ^ 12 ^ n * d) (3 * M) := by
  have hp : d ≤ d ^ 12 ^ n := le_self_pow₀ h.one (by positivity)
  have hs := (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) 2).trans h.size
  have hh := one_le_mul_of_one_le_of_one_le (h.one.trans hp) h.one
  refine Bi.of_int (hs.trans hp) hh h.m1 ?_
  have c : (d ^ 12 ^ n) ^ 6 * (d ^ 12 ^ n * d) ≤ D := by
    simpa only [cost, pow_succ, pow_mul, ← mul_assoc] using h.degree
  intro P size nz
  have fit := size.mono ((le_mul_of_one_le_right (by positivity) hh).trans c) c
  have pne : P ≠ 0 := fun e ↦ nz (by rw [e, map_zero])
  exact (log_bounds nz).mpr ⟨h.gap pne fit, h.cap fit⟩

private lemma Fits.as_algebraic {P : MvPolynomial ι ℤ} (f : Fits d P) (h : 1 ≤ d) :
    MvSize d d d (map (algebraMap ℤ (algebraicClosure ℚ ℂ)) P) :=
  (IntMvSize.mvSize _ f (zero_le_one.trans h)).mono le_rfl h le_rfl

private lemma Gate.traverse [Finite ι] (h : Gate a D M d M' n)
    {z : Fin n → ℂ} (hz : ∀ i, Over a d (z i)) : Bi z d d d M' := by
  have paths : Paths a z d d d := by
    apply paths_of_individual
    intro i
    obtain ⟨P, ne, fit, root⟩ := hz i
    refine ⟨_, fit.as_algebraic h.one, ?_⟩
    rw [Holds, atTuple_map]
    exact ⟨h.gap.spec_ne ne (fit.inc h.deg), root⟩
  have hm := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 3) h.m1
  have step := (Bi.paths paths h.size h.one h.one hm h.start).comp Sum.inr_injective
  rw [Sum.elim_comp_inr, ← mul_assoc, ← pow_succ] at step
  exact step.mono le_rfl le_rfl le_rfl h.loss

lemma Gate.transfer [Finite ι] [Finite κ] (h : Gate a D M d M' (Nat.card κ))
    {z : κ → ℂ} (hz : ∀ i, Over a d (z i))
    {P} (f : Fits d P) (ne : aeval z P ≠ 0) : exp (-M') ≤ ‖aeval z P‖ := by
  have b : Bi z d d d M' :=
    Bi.of_surj (Finite.equivFin κ).symm.surjective (h.traverse fun _ ↦ hz _)
  have v := b (f.as_algebraic h.one)
  rw [aeval_map_algebraMap] at v
  exact ((log_bounds ne).mp (v ne)).1

lemma Fits.sub (i j : ι) (h : 1 ≤ d) : Fits d (X i - X j) := by
  classical
  constructor
  · apply le_trans _ h
    exact Nat.cast_le_one.mpr ((totalDegree_sub ..).trans (by simp))
  · intro m
    apply le_trans _ (one_le_exp (zero_le_one.trans h))
    change ‖(AddMonoidAlgebra.coeff (X i - X j : MvPolynomial ι ℤ)) m‖ ≤ 1
    rw [coeff_sub, coeff_X, coeff_X]
    split_ifs <;> norm_num

lemma Over.base (h : 1 ≤ d) (i : ι) : Over a d (a i) := by
  refine ⟨_, sub_ne_zero.mpr ?_, Fits.sub none (some i) h, ?_⟩
  · exact X_injective.ne (by simp)
  · simp [eval_atTuple, snoc]

lemma Gate.sep [Finite ι] (h : Gate a D M d M' 2)
    {z w} (hz : Over a d z) (hw : Over a d w) (ne : z ≠ w) :
    exp (-M') ≤ dist z w := by
  let y : Bool → ℂ := fun i ↦ if i then z else w
  have hy : ∀ i, Over a d (y i) := by
    rintro (_|_)
    · exact hw
    · exact hz
  have g : Gate a D M d M' (Nat.card Bool) := by simpa
  have v := g.transfer hy (Fits.sub true false h.one)
  rw [map_sub, aeval_X, aeval_X] at v
  rw [dist_eq_norm]
  exact v (sub_ne_zero.mpr ne)

lemma isolated_eval {p : Polynomial ℂ} {z : ℂ} {C : ℝ}
    (lead : exp (-M) ≤ ‖p.leadingCoeff‖) (deg : p.natDegree ≤ d)
    (hC : 0 ≤ C)
    (far : ∀ w, p.eval w = 0 → exp (-C) ≤ dist z w) :
    exp (-(M + d * C)) ≤ ‖p.eval z‖ := by
  have s := IsAlgClosed.splits p
  rw [s.eval_eq_prod_roots z, norm_mul, neg_add, exp_add]
  refine mul_le_mul lead ?_ (exp_pos _).le (norm_nonneg _)
  have h := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun _ => exp (-C)) (fun w => NormedField.toMulRingNorm ℂ (z - w))
    (fun _ _ => (exp_pos _).le)
    (fun w hw => le_trans (far w (Polynomial.mem_roots'.mp hw).2) (dist_eq_norm z w).le)
  rw [Multiset.map_const', Multiset.prod_replicate, ← s.natDegree_eq_card_roots,
    p.roots.prod_hom' (NormedField.toMulRingNorm ℂ) (fun w => z - w)] at h
  refine le_trans ?_ h
  rw [← exp_nat_mul, exp_le_exp, mul_neg, neg_le_neg_iff]
  exact mul_le_mul_of_nonneg_right deg hC

lemma Gap.near (ha : Gap a D M) {P} (h : P ≠ 0) (f : Fits d P) (hd : d ≤ D)
    {z C} (hC : 0 ≤ C)
    (tiny : ‖aeval (snoc a z) P‖ < exp (-(M + d * C))) :
    ∃ w, (atTuple a P).eval w = 0 ∧ dist w z < exp (-C) := by
  by_contra! none
  rw [← eval_atTuple] at tiny
  have deg := (Nat.cast_le.mpr (natDegree_atTuple a P)).trans f.deg
  apply tiny.not_ge
  exact isolated_eval (ha.leading h (f.inc hd)) deg hC
    (fun w hw ↦ dist_comm w z ▸ none w hw)

/-! ## Asymptotic scales -/

open Filter

noncomputable def amp (k : ℕ) (s : ℝ) := (k : ℝ) ^ s

variable {k : ℕ} {s t : ℝ}

lemma amp_nonneg : 0 ≤ amp k s := rpow_nonneg (Nat.cast_nonneg _) _

lemma amp_pos (hk : 1 ≤ k) : 0 < amp k s :=
  rpow_pos_of_pos (Nat.cast_pos.mpr hk) _

lemma amp_mono (hk : 1 ≤ k) (h : s ≤ t) : amp k s ≤ amp k t :=
  rpow_le_rpow_of_exponent_le (Nat.one_le_cast.mpr hk) h

lemma amp_mul (hk : 1 ≤ k) : amp k s * amp k t = amp k (s + t) :=
  (rpow_add (Nat.cast_pos.mpr hk) _ _).symm

lemma amp_pow : amp k s ^ n = amp k (s * n) :=
  (rpow_mul_natCast (Nat.cast_nonneg _) ..).symm

lemma amp_rescale : amp (k ^ n) s = amp k (n * s) := by
  rw [amp, amp, Nat.cast_pow, rpow_natCast_mul (Nat.cast_nonneg _)]

lemma amp_top (h : 0 < s) : Tendsto (fun k ↦ amp k s) atTop atTop :=
  (tendsto_rpow_atTop h).comp tendsto_natCast_atTop_atTop

lemma amp_large (c : ℝ) (s) (h : 0 < s) : ∀ᶠ k in atTop, c ≤ amp k s :=
  (amp_top h).eventually (eventually_ge_atTop c)

lemma amp_lt (c s t : ℝ) (h : s < t) : ∀ᶠ k in atTop, c * amp k s < amp k t := by
  filter_upwards [eventually_ge_atTop 1,
    (amp_top (sub_pos.mpr h)).eventually (eventually_gt_atTop c)] with k hk h
  exact (mul_lt_mul_of_pos_right h (amp_pos hk)).trans_eq (by rw [amp_mul hk, sub_add_cancel])

lemma amp_exp_lt (s t : ℝ) (hs : 0 < t) (h : s < t) :
    ∀ᶠ k in atTop, exp (-amp k t) + exp (-amp k t) < exp (-amp k s) := by
  filter_upwards [amp_large 2 _ hs, amp_lt 2 _ _ h] with k a b
  rw [← two_mul]
  exact (mul_le_mul_of_nonneg_right (show 2 ≤ exp 1 from
    le_trans (by norm_num) (add_one_le_exp 1)) (exp_pos _).le).trans_lt
      (by rw [← exp_add, exp_lt_exp]; linarith)

/-- Positive power gap quality, attained at arbitrarily large scales. -/
structure RecurrentGap (a : ι → ℂ) (s : ℝ) : Prop where
  pos : 0 < s
  small : s < 1/10
  freq : ∃ᶠ k in atTop, Gap a (amp k s) (amp k (1 - s))

lemma RecurrentGap.reindex (ha : RecurrentGap a s) {r : κ → ι} (hr : Function.Injective r) :
    RecurrentGap (a ∘ r) s := by
  refine ⟨ha.pos, ha.small, ha.freq.mono ?_⟩
  intro k h P ne f
  rw [← aeval_rename]
  refine h ((map_ne_zero_iff _ (rename_injective _ hr)).mpr ne)
    ⟨(Nat.cast_le.mpr (totalDegree_rename_le ..)).trans f.deg, fun i ↦ ?_⟩
  change ‖(AddMonoidAlgebra.coeff (rename r P)) i‖ ≤ exp (amp k s)
  by_cases hi : i ∈ Set.range (Finsupp.mapDomain r)
  · obtain ⟨j,rfl⟩ := hi
    rw [coeff_rename_mapDomain r hr]
    exact f.coeff j
  rw [coeff_rename_eq_zero _ _ _ (fun j h ↦ (hi ⟨j,h⟩).elim), norm_zero]
  exact (exp_pos _).le

lemma RecurrentGap.indep (ha : RecurrentGap a s) : AlgebraicIndependent ℚ a := by
  have := (IsFractionRing.isAlgebraic_iff' ℤ ℤ ℚ).mp inferInstance
  suffices AlgebraicIndependent ℤ a from this.extendScalars ℚ
  rw [algebraicIndependent_iff]
  intro P h
  have b : ∀ᶠ k in atTop, ∀ i ∈ P.support, ‖P.coeff i‖ ≤ amp k s :=
    (eventually_all_finset _).mpr fun _ _ ↦ amp_large _ _ ha.pos
  obtain ⟨k, g, d, c⟩ :=
    (ha.freq.and_eventually ((amp_large P.totalDegree _ ha.pos).and b)).exists
  by_contra ne
  refine (g.eval_ne ne ⟨d, fun i ↦ ?_⟩) h
  by_cases e : P.coeff i = 0
  · rw [e, norm_zero]; exact (exp_pos _).le
  exact (c i (by simpa using e)).trans (le_trans (le_add_of_nonneg_right zero_le_one) (add_one_le_exp _))

/-! ## The one-coordinate seed -/

namespace Seed
noncomputable section

private abbrev origin : Empty → ℂ := Empty.elim

private lemma gap (hm : 0 ≤ M) : Gap origin D M := by
  intro P ne _
  obtain ⟨z,rfl⟩ := C_surjective _ P
  have hz : z ≠ 0 := fun e ↦ ne (by rw [e, map_zero])
  refine (exp_le_one_iff.mpr (neg_nonpos.mpr hm)).trans ?_
  rw [aeval_C, eq_intCast, Complex.norm_intCast]
  exact_mod_cast Int.one_le_abs hz

private lemma cap : Cap origin D D := by
  intro P f
  obtain ⟨z,rfl⟩ := C_surjective _ P
  rw [aeval_C, eq_intCast, Complex.norm_intCast, ← Int.norm_eq_abs]
  classical
  simpa only [coeff_C, ite_true] using f.coeff 0

-- Throughout the seed argument gaps are compared via
-- transfer from the empty tuple at quarter-power cost.
private abbrev e : ℝ := 1/10000

private lemma gates : ∀ᶠ k in atTop,
    Gate origin (amp k (1/4)) (amp k (1/4)) (amp k (2*e)) (amp k (1/3)) 2 := by
  filter_upwards [eventually_ge_atTop 1, amp_large 1 (1/4) (by norm_num),
    amp_large 4 (2*e) (by norm_num [e]), amp_lt (3 ^ 3) (1/4) (1/3) (by norm_num)]
    with k hk a b c
  refine ⟨gap amp_nonneg, cap, a, ?_, ?_, c.le⟩
  · exact le_trans (by norm_num) b
  · rw [amp_pow]
    exact amp_mono hk (by norm_num [e,cost])

private def Watches (x : ℂ) (k : ℕ) (w : ℂ) : Prop :=
  Over origin (amp k e) w ∧ dist w x < exp (-amp k (1/2))

private lemma finds {x : ℂ}
    (h : ∀ᶠ k in atTop, ¬Gap (snoc origin x) (amp k e) (amp k (1-e))) :
    ∀ᶠ k in atTop, ∃ w, Watches x k w := by
  filter_upwards [h, eventually_ge_atTop 1] with k h hk
  unfold Gap at h
  push Not at h
  obtain ⟨P,ne,f,tiny⟩ := h
  -- We can use zero gap cost here since the base tuple is empty.
  have less : 0 + amp k e * amp k (1/2) ≤ amp k (1-e) := by
    rw [zero_add, amp_mul hk]
    exact amp_mono hk (by norm_num [e])
  obtain ⟨w,root,close⟩ := (gap le_rfl).near ne f le_rfl amp_nonneg
    (tiny.trans_le (exp_le_exp.mpr (neg_le_neg less)))
  exact ⟨w, ⟨P, ne, f, root⟩, close⟩

private lemma pairs (x : ℂ) : ∀ᶠ k in atTop, ∀ z w, Watches x k z →
    Watches x (k+1) w → z = w := by
  filter_upwards [gates, eventually_ge_atTop 2,
    amp_exp_lt (1/3) (1/2) (by norm_num) (by norm_num)] with k g hk sep z w hz hw
  have a : amp k e ≤ amp k (2*e) := amp_mono (by omega) (by norm_num [e])
  have b : amp (k+1) e ≤ amp k (2*e) := by
    have le : k + 1 ≤ k ^ 2 := by nlinarith
    calc
      _ ≤ amp (k ^ 2) e :=
        rpow_le_rpow (by positivity) (Nat.cast_le.mpr le) (by norm_num [e])
      _ = _ := by rw [amp_rescale]; norm_num
  have c : exp (-amp (k+1) (1/2)) ≤ exp (-amp k (1/2)) :=
    exp_le_exp.mpr (neg_le_neg
      (rpow_le_rpow (by positivity) (Nat.cast_le.mpr (by omega)) (by norm_num)))
  by_contra ne
  refine (g.sep (hz.1.inc a) (hw.1.inc b) ne).not_gt ?_
  exact (dist_triangle_right z w x).trans_lt
    ((add_lt_add hz.2 (hw.2.trans_le c)).trans sep)

private lemma single {x : ℂ} (ht : Transcendental ℚ x) :
    RecurrentGap (snoc origin x) e := by
  refine ⟨by norm_num [e], by norm_num [e], fun h ↦ ?_⟩
  obtain ⟨N, hN⟩ := ((finds h).and (pairs x)).exists_forall_of_atTop
  obtain ⟨w, hw⟩ := (hN N le_rfl).1
  have extend (k : ℕ) (hk : N ≤ k) : Watches x k w := by
    induction k, hk using Nat.le_induction with
    | base => exact hw
    | succ k hk ih =>
      obtain ⟨z,hz⟩ := (hN (k+1) (by omega)).1
      rw [(hN k hk).2 w z ih hz]
      exact hz
  have : dist w x ≤ 0 :=
    ge_of_tendsto (tendsto_exp_neg_atTop_nhds_zero.comp (amp_top (show 0 < (1:ℝ)/2 by norm_num)))
      (by filter_upwards [eventually_ge_atTop N] with k hk using (extend k hk).2.le)
  obtain rfl : x = w := (dist_le_zero.mp this).symm
  obtain ⟨P, ne, _, root⟩ := hw.1
  rw [eval_atTuple] at root
  have ht' : Transcendental ℤ x := ht.restrictScalars (FaithfulSMul.algebraMap_injective ℤ ℚ)
  have hi : AlgebraicIndependent ℤ (snoc origin x) :=
    algebraicIndependent_unique_type_iff.mpr (by
      rw [Subsingleton.elim (default : Option Empty) none]; exact ht')
  exact ne (algebraicIndependent_iff.mp hi P root)

lemma start {x : ℂ} (ht : Transcendental ℚ x) :
    ∃ s, RecurrentGap (fun _ : Fin 1 ↦ x) s :=
  ⟨_, (single ht).reindex (r := fun _ ↦ none) (Function.injective_of_subsingleton _)⟩

end
end Seed

/-! ## Maximal choice

Select a coordinate tuple with the good-scales property containing xᵢ,
of maximal possible length. Thus appending any further coordinate loses
even the weakest power of the gap quality, i.e., at all sufficiently
large scales we have a very small approximation with very small degree
and coefficients.
-/

structure MaximalGap (x : ι → ℂ) {m : ℕ} (idx : Fin m → ι) (s : ℝ) : Prop
    extends RecurrentGap (x ∘ idx) s where
  stop (i : ι) (t : ℝ) : ¬RecurrentGap (snoc (x ∘ idx) (x i)) t

lemma exists_maximalGap [Fintype ι] (x : ι → ℂ) (i : ι) (ht : Transcendental ℚ (x i)) :
    ∃ (m : ℕ) (idx : Fin m → ι) (s : ℝ), i ∈ Set.range idx ∧ MaximalGap x idx s := by
  let S : Set ℕ := {m | ∃ (idx : Fin m → ι), i ∈ Set.range idx ∧ ∃ s, RecurrentGap (x ∘ idx) s}
  have sne : S.Nonempty := ⟨1, fun _ ↦ i, ⟨0, rfl⟩, Seed.start ht⟩
  have bdd : BddAbove S := by
    use Fintype.card ι
    rintro m ⟨idx, _, s, h⟩
    simpa using Fintype.card_le_of_injective idx h.indep.injective.of_comp
  obtain ⟨idx, hi, s, h⟩ := Nat.sSup_mem sne bdd
  refine ⟨_, idx, s, hi, h, ?_⟩
  intro j t bigger
  have mem : sSup S + 1 ∈ S := by
    let e := _root_.finSuccEquiv (sSup S)
    refine ⟨snoc idx j ∘ e, ?_, t, ?_⟩
    · obtain ⟨l, hl⟩ := hi
      refine ⟨e.symm (some l), ?_⟩
      rw [Function.comp_apply, e.apply_symm_apply]; exact hl
    · have eq : x ∘ snoc idx j = snoc (x ∘ idx) (x j) := by
        ext1 b; cases b <;> rfl
      rw [← Function.comp_assoc, eq]
      exact bigger.reindex e.injective
  exact Nat.not_succ_le_self _ (le_csSup bdd mem)

lemma MaximalGap.approx {x : ι → ℂ} {m} {idx : Fin m → ι}
    (h : MaximalGap x idx s) (i : ι) (t : ℝ) (ht : 0 < t) (ht' : t < 1/10) :
    ∀ᶠ k in atTop, ∃ P, P ≠ 0 ∧ Fits (amp k t) P ∧
      ‖aeval (snoc (x ∘ idx) (x i)) P‖ < exp (-amp k 3) := by
  have ev : ∀ᶠ l in atTop,
      ¬Gap (snoc (x ∘ idx) (x i)) (amp l (t/4)) (amp l (1 - t/4)) :=
    not_frequently.mp fun f ↦ h.stop i (t/4) ⟨by linarith, by linarith, f⟩
  filter_upwards [eventually_ge_atTop 1,
    (tendsto_pow_atTop (by decide : 4 ≠ 0)).eventually ev] with k hk ev
  rw [amp_rescale, amp_rescale, show ((4:ℕ) : ℝ) * (t/4) = t by push_cast; ring,
    Gap] at ev
  push Not at ev
  obtain ⟨P,ne,f,tiny⟩ := ev
  exact ⟨P,ne,f,tiny.trans_le (exp_le_exp.mpr (neg_le_neg (amp_mono hk (by push_cast; linarith))))⟩

end OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap
