module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.ApproximationFamilies
import OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation.TwoBoxBounds
import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# Algebraic approximation at recurring scales

Iterated resultants transfer lower bounds to tuples of nearby algebraic roots.
Choosing a maximal subtuple with a recurring polynomial gap gives controlled
equations for the remaining coordinates. The equations can be chosen to have a
derivative bounded away from zero at the selected root. The two-box estimate
gives the final simultaneous archimedean and p-adic test.
-/

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation

open MvPolynomial OAI.NumberTheory.Transcendence.Arith Elim Real Dioph
open Schanuel.PolynomialGap (Fits cost cost_pos amp amp_lt amp_large amp_nonneg
  amp_mul amp_mono amp_pow amp_exp_lt amp_top amp_rescale)

variable {ℓ : ℕ} [Fact ℓ.Prime] {ι κ : Type} {a : ι → ℂ_[ℓ]} {D d M M' : ℝ}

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

/-- An integer polynomial of bounded degree and coefficient size relates
`z` to the base coordinates `a`. -/
def HasBoundedRelation (a : ι → ℂ_[ℓ]) (d : ℝ) (z : ℂ_[ℓ]) : Prop :=
  ∃ P, P ≠ 0 ∧ Fits d P ∧ (atTuple a P).eval z = 0

lemma HasBoundedRelation.inc {z} (h : HasBoundedRelation a d z) (hd : d ≤ D) : HasBoundedRelation a D z :=
  h.imp fun _ r ↦ ⟨r.1, r.2.1.inc hd, r.2.2⟩

/-- Bounds that transfer polynomial separation to a tuple of `n` roots. -/
structure RootTransferBounds (a : ι → ℂ_[ℓ]) (D M d M' : ℝ) (n : ℕ) : Prop where
  gap : Gap a D M
  caps (i : ι) : ‖a i‖ ≤ 1
  m1 : 1 ≤ M
  size : (Nat.card ι : ℝ) + n + 2 ≤ d
  degree : d ^ cost n ≤ D
  loss : 3 ^ (n+1) * M ≤ M'

variable {n : ℕ}

lemma RootTransferBounds.one (h : RootTransferBounds a D M d M' n) : 1 ≤ d :=
  (one_le_two.trans (le_add_of_nonneg_left (by positivity))).trans h.size

lemma RootTransferBounds.deg (h : RootTransferBounds a D M d M' n) : d ≤ D :=
  (le_self_pow₀ h.one (cost_pos n)).trans h.degree

-- BiInt uses canonical integer algebra. For Cp this needn't be
-- definitionally the one used for aeval elsewhere.
private lemma biInt_of {K : Type} [NormedField K] [alg : Algebra ℤ K] {x : ι → K}
    (h : ∀ ⦃f⦄, IntMvSize d D f → aeval x f ≠ 0 → |log ‖aeval x f‖| ≤ M) :
    BiInt x d D M := by
  obtain rfl : alg = Ring.toIntAlgebra K := Subsingleton.elim _ _
  exact h

private lemma RootTransferBounds.start [Finite ι] (h : RootTransferBounds a D M d M' n) :
    Bi a (d ^ 12 ^ n) (d ^ 12 ^ n) (d ^ 12 ^ n * d) (3 * M) := by
  have hp : d ≤ d ^ 12 ^ n := le_self_pow₀ h.one (by positivity)
  have hs := (add_le_add_left (le_add_of_nonneg_right (Nat.cast_nonneg n)) 2).trans h.size
  have hd2 := one_le_mul_of_one_le_of_one_le (h.one.trans hp) h.one
  refine Bi.of_int (hs.trans hp) hd2 h.m1 (biInt_of ?_)
  have c : (d ^ 12 ^ n) ^ 6 * (d ^ 12 ^ n * d) ≤ D := by
    simpa only [cost, pow_succ, pow_mul, ← mul_assoc] using h.degree
  intro P size nz
  have fit := size.mono ((le_mul_of_one_le_right (by positivity) hd2).trans c) c
  have pne : P ≠ 0 := fun e ↦ nz (by rw [e, map_zero])
  exact (log_bounds nz).mpr ⟨h.gap pne fit, (Window.norm_aeval_le_one h.caps P).trans
    (one_le_exp (zero_le_one.trans h.m1))⟩

private lemma as_algebraic {P : MvPolynomial ι ℤ} (f : Fits d P) (h : 1 ≤ d) :
    MvSize d d d (map (algebraMap ℤ (algebraicClosure ℚ ℂ_[ℓ])) P) := by
  rw [show algebraMap ℤ (algebraicClosure ℚ ℂ_[ℓ]) = Int.castRingHom _ from Subsingleton.elim _ _]
  exact (IntMvSize.mvSize _ f (zero_le_one.trans h)).mono le_rfl h le_rfl

private lemma RootTransferBounds.traverse [Finite ι] (h : RootTransferBounds a D M d M' n)
    {z : Fin n → ℂ_[ℓ]} (hz : ∀ i, HasBoundedRelation a d (z i)) : Bi z d d d M' := by
  have paths : Paths a z d d d := by
    apply paths_of_individual
    intro i
    obtain ⟨P, ne, fit, root⟩ := hz i
    refine ⟨_, as_algebraic fit h.one, ?_⟩
    rw [Holds, atTuple_map]
    exact ⟨h.gap.spec_ne ne (fit.inc h.deg), root⟩
  have hm := one_le_mul_of_one_le_of_one_le (by norm_num : (1:ℝ) ≤ 3) h.m1
  have step := (Bi.paths paths h.size h.one h.one hm h.start).comp Sum.inr_injective
  rw [Sum.elim_comp_inr, ← mul_assoc, ← pow_succ] at step
  exact step.mono le_rfl le_rfl le_rfl h.loss

-- Given a base gap and allowing for the complexity cost of κ steps,
-- transfer the lower bound to nonzero evaluations on κ chosen roots.
lemma RootTransferBounds.transfer [Finite ι] [Finite κ] (h : RootTransferBounds a D M d M' (Nat.card κ))
    {z : κ → ℂ_[ℓ]} (hz : ∀ i, HasBoundedRelation a d (z i))
    {P} (f : Fits d P) (ne : aeval z P ≠ 0) : exp (-M') ≤ ‖aeval z P‖ := by
  have b : Bi z d d d M' :=
    Bi.of_surj (Finite.equivFin κ).symm.surjective (h.traverse fun _ ↦ hz _)
  have v := b (as_algebraic f h.one)
  rw [aeval_map_algebraMap] at v
  exact ((log_bounds ne).mp (v ne)).1

lemma HasBoundedRelation.base (h : 1 ≤ d) (i : ι) : HasBoundedRelation a d (a i) := by
  refine ⟨_, sub_ne_zero.mpr ?_, Schanuel.PolynomialGap.Fits.sub none (some i) h, ?_⟩
  · exact X_injective.ne (by simp)
  · simp [eval_atTuple, snoc]

lemma RootTransferBounds.sep [Finite ι] (h : RootTransferBounds a D M d M' 2)
    {z w} (hz : HasBoundedRelation a d z) (hw : HasBoundedRelation a d w) (ne : z ≠ w) :
    exp (-M') ≤ dist z w := by
  let y : Bool → ℂ_[ℓ] := fun i ↦ if i then z else w
  have hy : ∀ i, HasBoundedRelation a d (y i) := by
    rintro (_|_)
    · exact hw
    · exact hz
  have g : RootTransferBounds a D M d M' (Nat.card Bool) := by simpa
  have v := g.transfer hy (Schanuel.PolynomialGap.Fits.sub true false h.one)
  rw [map_sub, aeval_X, aeval_X] at v
  rw [dist_eq_norm]
  exact v (sub_ne_zero.mpr ne)

lemma isolated_eval {p : Polynomial ℂ_[ℓ]} {z : ℂ_[ℓ]} {C : ℝ}
    (lead : exp (-M) ≤ ‖p.leadingCoeff‖) (deg : p.natDegree ≤ d)
    (hC : 0 ≤ C)
    (far : ∀ w, p.eval w = 0 → exp (-C) ≤ dist z w) :
    exp (-(M + d * C)) ≤ ‖p.eval z‖ := by
  have s := IsAlgClosed.splits p
  rw [s.eval_eq_prod_roots z, norm_mul, neg_add, exp_add]
  refine mul_le_mul lead ?_ (exp_pos _).le (norm_nonneg _)
  have h := Multiset.prod_map_le_prod_map₀ (s := p.roots)
    (fun _ => exp (-C)) (fun w => NormedField.toMulRingNorm ℂ_[ℓ] (z - w))
    (fun _ _ => (exp_pos _).le)
    (fun w hw => le_trans (far w (Polynomial.mem_roots'.mp hw).2) (dist_eq_norm z w).le)
  rw [Multiset.map_const', Multiset.prod_replicate, ← s.natDegree_eq_card_roots,
    p.roots.prod_hom' (NormedField.toMulRingNorm ℂ_[ℓ]) (fun w => z - w)] at h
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

variable {s : ℝ}

/-- Positive power gap quality, attained at arbitrarily large scales. -/
structure RecurrentGap (a : ι → ℂ_[ℓ]) (s : ℝ) : Prop where
  pos : 0 < s
  small : s < 1/10
  freq : ∃ᶠ k in atTop, Gap a (amp k s) (amp k (1 - s))

lemma RecurrentGap.reindex (ha : RecurrentGap a s) {r : κ → ι} (hr : Function.Injective r) :
    RecurrentGap (a ∘ r) s := by
  refine ⟨ha.pos, ha.small, ha.freq.mono ?_⟩
  exact fun _ h ↦ h.reindex hr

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

private abbrev origin : Empty → ℂ_[ℓ] := Empty.elim

private lemma gap : Gap (origin (ℓ := ℓ)) D D := by
  intro P ne f
  obtain ⟨z,rfl⟩ := C_surjective _ P
  have hz : z ≠ 0 := fun e ↦ ne (by rw [e,map_zero])
  rw [aeval_C,eq_intCast,exp_neg]
  apply le_trans _ (inv_norm_int_le_padicNorm hz)
  apply (inv_le_inv₀ (exp_pos _) (norm_pos_iff.mpr hz)).mpr
  classical
  simpa only [coeff_C,ite_true] using f.coeff 0

-- Throughout the seed argument gaps are compared via
-- transfer from the empty tuple at quarter-power cost.
private abbrev e : ℝ := 1/10000

private lemma gates : ∀ᶠ k in atTop,
    RootTransferBounds (origin (ℓ := ℓ)) (amp k (1/4)) (amp k (1/4)) (amp k (2*e)) (amp k (1/3)) 2 := by
  filter_upwards [eventually_ge_atTop 1, amp_large 1 (1/4) (by norm_num),
    amp_large 4 (2*e) (by norm_num [e]), amp_lt (3 ^ 3) (1/4) (1/3) (by norm_num)]
    with k hk a b c
  refine ⟨gap, fun i ↦ i.elim, a, ?_, ?_, c.le⟩
  · exact le_trans (by norm_num) b
  · rw [amp_pow]
    exact amp_mono hk (by norm_num [e,cost])

private def Watches (x : ℂ_[ℓ]) (k : ℕ) (w : ℂ_[ℓ]) : Prop :=
  HasBoundedRelation origin (amp k e) w ∧ dist w x < exp (-amp k (1/2))

private lemma finds {x : ℂ_[ℓ]}
    (h : ∀ᶠ k in atTop, ¬Gap (snoc origin x) (amp k e) (amp k (1-e))) :
    ∀ᶠ k in atTop, ∃ w, Watches x k w := by
  filter_upwards [h, eventually_ge_atTop 1,
    amp_lt 2 (e + 1/2) (1-e) (by norm_num [e])] with k h hk hl
  unfold Gap at h
  push Not at h
  obtain ⟨P,ne,f,tiny⟩ := h
  have less : amp k e + amp k e * amp k (1/2) ≤ amp k (1-e) := by
    rw [amp_mul hk]
    have : amp k e ≤ amp k (e + 1/2) := amp_mono hk (by linarith)
    linarith only [hl,this]
  obtain ⟨w,root,close⟩ := gap.near ne f le_rfl amp_nonneg
    (tiny.trans_le (exp_le_exp.mpr (neg_le_neg less)))
  exact ⟨w, ⟨P, ne, f, root⟩, close⟩

private lemma pairs (x : ℂ_[ℓ]) : ∀ᶠ k in atTop, ∀ z w, Watches x k z →
    Watches x (k+1) w → z = w := by
  filter_upwards [gates (ℓ := ℓ), eventually_ge_atTop 2,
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

private lemma single {x : ℂ_[ℓ]} (ht : Transcendental ℚ x) :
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

lemma start {x : ℂ_[ℓ]} (ht : Transcendental ℚ x) :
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

structure MaximalGap (x : ι → ℂ_[ℓ]) {m : ℕ} (idx : Fin m → ι) (s : ℝ) : Prop
    extends RecurrentGap (x ∘ idx) s where
  stop (i : ι) (t : ℝ) : ¬RecurrentGap (snoc (x ∘ idx) (x i)) t

lemma exists_maximalGap [Fintype ι] (x : ι → ℂ_[ℓ]) (i : ι) (ht : Transcendental ℚ (x i)) :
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

lemma MaximalGap.approx {x : ι → ℂ_[ℓ]} {m} {idx : Fin m → ι}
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

/-! ## Refining to simple roots -/

lemma jet_eval (a : ι → ℂ_[ℓ]) (P : MvPolynomial (Option ι) ℤ) (k : ℕ) :
    atTuple a ((pderiv none)^[k] P) = Polynomial.derivative^[k] (atTuple a P) := by
  classical
  have step Q : atTuple a (pderiv none Q) =
      Polynomial.derivative (atTuple a (Q : MvPolynomial (Option ι) ℤ)) := by
    induction Q using MvPolynomial.induction_on with
    | C z => simp [atTuple]
    | add _ _ ih jh => rw [map_add, map_add, map_add, map_add, ih, jh]
    | mul_X Q i ih =>
      rw [pderiv_mul, map_add, map_mul, map_mul, map_mul,
        Polynomial.derivative_mul, ih]
      cases i <;> simp [pderiv_X, atTuple, snoc]
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', step, ih, Function.iterate_succ_apply']

lemma diff_size {P : MvPolynomial ι ℤ} (i : ι) (h : IntMvSize d M P) :
    IntMvSize d (M+d) (pderiv i P) := by
  constructor
  · refine (Nat.cast_le.mpr ?_).trans h.deg
    apply Finset.sup_le
    intro m hm
    rw [mem_support_iff, coeff_pderiv] at hm
    have := le_totalDegree (mem_support_iff.mpr (left_ne_zero_of_mul hm))
    rw [Finsupp.sum_add_index' (fun _ => rfl) (fun _ _ _ => rfl)] at this
    exact le_trans (Nat.le_add_right _ _) this
  · intro m
    change ‖AddMonoidAlgebra.coeff (pderiv i P) m‖ ≤ exp (M + d)
    rw [coeff_pderiv]
    by_cases z : AddMonoidAlgebra.coeff P (m + Finsupp.single i 1) = 0
    · rw [z,zero_mul,norm_zero]; exact (exp_pos _).le
    have u := monomial_le_degreeOf i (mem_support_iff.mpr z)
    rw [Finsupp.add_apply, Finsupp.single_eq_same] at u
    rw [exp_add, norm_mul, ← Nat.cast_add_one, Int.norm_natCast]
    apply mul_le_mul (h.coeff _) _ (Nat.cast_nonneg _) (exp_pos _).le
    exact (Nat.cast_le.mpr (u.trans (degreeOf_le_totalDegree ..))).trans
      (h.deg.trans (by linarith [add_one_le_exp d]))

lemma jet_size {P : MvPolynomial ι ℤ} (i : ι) (h : Fits d P) (d1 : 1 ≤ d)
    {k : ℕ} (hk : k ≤ d) : Fits (2*d^2) ((pderiv i)^[k] P) := by
  have f (n : ℕ) : IntMvSize d (d+n*d) ((pderiv i)^[n] P) := by
    induction n with
    | zero => simpa using h
    | succ n ih =>
      rw [Function.iterate_succ_apply', Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact diff_size i ih
  exact (f k).mono (by nlinarith) (by nlinarith)

-- If a root has multiplicity m+1, switch to the m-th derivative;
-- this makes the root simple with controlled cost. Synchronization even the next
-- derivative through the transfer theorem.
lemma RootTransferBounds.refineRoot [Finite ι] (h : RootTransferBounds a D M d M' (Nat.card (Option ι)))
    {t : ℝ} {z : ℂ_[ℓ]} (t1 : 1 ≤ t) (cost : 2*t^2 ≤ d) (root : HasBoundedRelation a t z) :
    ∃ Q, Fits (2*t^2) Q ∧ Q ≠ 0 ∧ (atTuple a Q).IsRoot z ∧
      exp (-M') ≤ ‖(atTuple a Q).derivative.eval z‖ := by
  have td : t ≤ d := (by nlinarith : t ≤ 2*t^2).trans cost
  have allOver : ∀ i, HasBoundedRelation a d (snoc a z i) := by
    rintro (_|i)
    · exact root.inc td
    · exact HasBoundedRelation.base h.one i
  obtain ⟨P,nz,f,r⟩ := root
  have pn := h.gap.spec_ne nz (f.inc (td.trans h.deg))
  obtain ⟨m,eqn⟩ := Nat.exists_eq_succ_of_ne_zero
    ((Polynomial.rootMultiplicity_pos pn).mpr r).ne'
  have hm : (m.succ : ℝ) ≤ t := by
    rw [← eqn]
    refine (Nat.cast_le.mpr (le_trans ?_ (natDegree_atTuple a P))).trans f.deg
    simpa using Polynomial.natDegree_le_of_dvd ((atTuple a P).pow_rootMultiplicity_dvd z) pn
  let Q := (pderiv none)^[m] P
  have dq : (atTuple a Q).derivative.eval z ≠ 0 := by
    unfold Q
    rw [jet_eval, ← Function.iterate_succ_apply' Polynomial.derivative, ← eqn,
      Polynomial.eval_iterate_derivative_rootMultiplicity, nsmul_eq_mul]
    exact mul_ne_zero (by exact_mod_cast Nat.factorial_ne_zero _)
      (Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero _ pn)
  refine ⟨Q, jet_size _ f t1 ((Nat.cast_le.mpr (Nat.le_succ _)).trans hm), ?_, ?_, ?_⟩
  · intro c
    exact dq (by rw [c,map_zero]; simp)
  · unfold Q
    rw [jet_eval]
    exact Polynomial.isRoot_iterate_derivative_of_lt_rootMultiplicity (by omega)
  · have low := h.transfer allOver ((jet_size none f t1 hm).inc cost)
    rw [← eval_atTuple, jet_eval, Function.iterate_succ_apply', ← jet_eval] at low
    exact low dq

/-! ## Diagonal selection of the sheets -/

open scoped Topology

lemma gates (hpos : 0 < s) (small : s < 1) (ha : ∀ i, ‖a i‖ ≤ 1)
    (n : ℕ) :
    ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ∀ᶠ k in atTop,
      Gap a (amp k s) (amp k (1-s)) →
        RootTransferBounds a (amp k s) (amp k (1-s)) (amp k ξ) (amp k (1-ξ)) n := by
  have ev : ∀ᶠ ξ in 𝓝[>] (0 : ℝ), ξ * cost n ≤ s :=
    (tendsto_nhdsWithin_of_tendsto_nhds
      (tendsto_id.mul_const (cost n : ℝ))).eventually
        (ge_mem_nhds (by simpa))
  filter_upwards [Ioo_mem_nhdsGT hpos,ev] with ξ ⟨hξ,less⟩ c
  filter_upwards [
    eventually_ge_atTop 1,
    amp_large ((Nat.card ι : ℝ) + n + 2) _ hξ,
    amp_large 1 _ (sub_pos.mpr small),
    amp_lt (3 ^ (n+1)) (1-s) (1-ξ) (by linarith)]
    with k hk width b loss gap
  refine ⟨gap,ha,b,width,?_,loss.le⟩
  rw [amp_pow]
  exact amp_mono hk c

variable [Fintype ι] {x : ι → ℂ_[ℓ]} {m : ℕ} {idx : Fin m → ι}

lemma liftRoots (h : MaximalGap x idx s) {t ξ : ℝ}
    (ht : 0 < t) (within : t ≤ ξ) (less : ξ < s) :
    ∀ᶠ k in atTop, Gap (x ∘ idx) (amp k s) (amp k (1-s)) →
      ∃ w : ι → ℂ_[ℓ], w ∘ idx = x ∘ idx ∧ dist w x ≤ exp (-amp k (1+4*ξ)) ∧
        ∀ i, HasBoundedRelation (x ∘ idx) (amp k t) (w i) := by
  have little := h.small
  filter_upwards [
    eventually_all.mpr (fun i ↦ h.approx i t ht (by linarith)),
    eventually_ge_atTop 1,
    amp_large 1 _ ht,
    amp_lt 2 (1-s) 3 (by linarith),
    amp_lt 2 (t + (1+4*ξ)) 3 (by linarith)]
    with k tiny hk big short room gap
  have find i : ∃ z, (i ∈ Set.range idx → z = x i) ∧
      dist z (x i) ≤ exp (-amp k (1+4*ξ)) ∧ HasBoundedRelation (x ∘ idx) (amp k t) z := by
    by_cases mem : i ∈ Set.range idx
    · obtain ⟨j,rfl⟩ := mem
      exact ⟨_, fun _ ↦ rfl, (dist_self _).trans_le (exp_pos _).le, HasBoundedRelation.base big j⟩
    obtain ⟨P,nz,f,v⟩ := tiny i
    have low : amp k (1-s) + amp k t * amp k (1+4*ξ) ≤ amp k 3 := by
      rw [amp_mul hk]; linarith only [short,room]
    obtain ⟨w,r,c⟩ := gap.near nz f (amp_mono hk (within.trans less.le)) amp_nonneg
      (v.trans_le (exp_le_exp.mpr (neg_le_neg low)))
    exact ⟨w, fun y ↦ (mem y).elim, c.le, P,nz,f,r⟩
  choose w base close root using find
  exact ⟨w,funext fun i ↦ base _ ⟨i,rfl⟩,
    (dist_pi_le_iff (exp_pos _).le).mpr close, root⟩

-- Combine window test, two uses of root transfer and diagonalization.
-- First pin a sufficiently small positive ξ (depending on s).
-- At stage n impose complexity at most k^t before refining roots,
-- with t small against ξ and 1/(n+1). Complexity still low afterwards
-- and gaps still pay for transfer. Take k suitably large along good scales.
lemma MaximalGap.family (h : MaximalGap x idx s) (hx : ∀ j, ‖x j‖ ≤ 1) :
    Nonempty (Family x idx) := by
  have ha (i) : ‖(x ∘ idx) i‖ ≤ 1 := hx _
  have sm : s < 1 := by linarith only [h.small]
  obtain ⟨R,hR,v⟩ := Window.eventually_test h.pos sm ha
  obtain ⟨ξ, ⟨hξ,less⟩, caps, caps', reach⟩ :=
    ((eventually_mem_set.mpr (Ioo_mem_nhdsGT h.pos)).and
      ((gates h.pos sm ha (Nat.card (Option (Fin m)))).and
        ((gates h.pos sm ha (Nat.card ι)).and v))).exists
  let τ (n : ℕ) : ℝ := 1 / (n + 1 : ℝ)
  have seek (n : ℕ) : ∃ k H w, n+2 ≤ k ∧ 1 ≤ H ∧ (H : ℕ) ≤ amp k (τ n) ∧
      IsApproximation x idx k H ξ R w := by
    let t := min (τ n) ξ / 4
    have tp : 0 < τ n := by unfold τ; positivity
    have ht : 0 < t := by unfold t; positivity
    have tτ : t+t < τ n := by unfold t; linarith only [tp,min_le_left (τ n) ξ]
    have tξ : t+t < ξ := by unfold t; linarith only [hξ,min_le_right (τ n) ξ]
    have within : t ≤ ξ := by linarith
    refine (show ∃ᶠ k in atTop, _ from ?_).exists
    apply h.freq.mp
    filter_upwards [
      liftRoots h ht within less,
      caps, caps', reach,
      amp_large 1 t ht, amp_lt 4 _ _ tτ, amp_lt 2 _ _ tξ,
      eventually_ge_atTop (n+2)]
      with k lifted g g' test big lt price hk gap
    have one : 1 ≤ k := by omega
    obtain ⟨w,b,c,r⟩ := lifted gap
    rw [← amp_mul one, ← sq] at lt price
    have pay : 1 ≤ 2 * amp k t ^ 2 := by nlinarith only [big]
    refine ⟨_, w, hk, Nat.one_le_cast.mp (pay.trans (Nat.le_ceil _)), ?_,
      b,c,?_,?_,test gap⟩
    · exact (Nat.ceil_lt_add_one (by positivity)).le.trans (by linarith only [lt,pay])
    · intro i
      obtain ⟨P,f,nz,rt,v⟩ := (g gap).refineRoot big price.le (r i)
      have f' := f.inc (Nat.le_ceil _)
      exact ⟨P,Nat.cast_le.mp f'.deg,f'.coeff,nz,rt,v⟩
    · intro P hd hc
      exact (g' gap).transfer (fun i ↦ (r i).inc (amp_mono one within)) ⟨hd,hc⟩
  choose k H w hk hH small sheet using seek
  have large (n) : 2 ≤ k n := (Nat.le_add_left _ _).trans (hk n)
  refine ⟨h.toRecurrentGap.indep, ξ, ⟨hξ,less.trans sm⟩, R, hR, k, large, ?_,
    H, hH, ?_, w, sheet⟩
  · exact tendsto_atTop_mono (fun n ↦ (Nat.le_add_right _ _).trans (hk n)) tendsto_id
  · intro ε hε
    filter_upwards [tendsto_one_div_add_atTop_nhds_zero_nat.eventually
      (ge_mem_nhds hε)] with n hn using
      (small n).trans (amp_mono (one_le_two.trans (large n)) hn)

public theorem HasApproximationFamilies.holds : HasApproximationFamilies := by
  constructor
  intro p _ ι _ x hx i ht
  obtain ⟨m,idx,s,hi,h⟩ := exists_maximalGap x i ht
  exact ⟨m,idx,hi,h.family hx⟩

end OAI.NumberTheory.Transcendence.PadicSchanuel.Approximation
