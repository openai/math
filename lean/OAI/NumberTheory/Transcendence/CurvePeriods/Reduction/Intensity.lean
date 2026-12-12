module

public import OAI.NumberTheory.Transcendence.CurvePeriods.Reduction.Gap
import OAI.NumberTheory.Transcendence.CurvePeriods.Geometry.Minimum
import OAI.NumberTheory.Transcendence.Arith.Geometry.MinimaBasic

/-!
# Controlling very small coefficients in the Plücker argument

To streamline the two-stage persistence in the paper, we first prove
a Liouville-type bound for any one row. This uses the no-tilt result
with a system assigning a weight exclusively to that row. A point
violating the bound has small ordinary height on the time scale of its
tilt; it lands in the span of the basis indices with nonpositive slopes.
The corresponding Plücker vector has no exponentially tilted entry.
Thus minors using our distinguished row would have to be
super-exponentially small, but determinant expansion then rules out
the tilt of our point too.

Applied back to the Plücker vectors in the general system, this rules out
the super-exponential regime altogether for nonzero coordinates at the
eligible places. So the gap argument proceeds without any stopping time.

We finish both assertions of `Reduction`. For trivial comparisons use the
no-tilt argument simultaneously at all places (`controls_all`), so there
is no need to input the classical algebraic Subspace Theorem. To pass to the
general case we do use an algebraic proxy. Instead of restricting to a
minimal fixed subspace as in the paper, we break archimedean rows into
their ground-field components, thus staying on the same ambient space.
We can compare *limits* of exterior minima with those for the proxy, and do not
need stabilization or an argument about escaping sets in the reduction.
All the limits are qualitative.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
open Arith Matrix Module Filter
open Real (exp log)
open Set (powersetCard)
open scoped Topology

variable {K : Type} [Field K] [NumberField K] {S : Marks K}
  {n : Type} [Fintype n] [DecidableEq n] {c : Comparison K n}
  (i : RootI K)

/-! ### Exchange estimate -/

section
variable {L : Type} [NormedField L] {k : ℕ}

omit [Fintype n] [DecidableEq n]

private lemma minor_le (X : Matrix n n L) (I : powersetCard n k) (y : n) {C : ℝ}
    (hC : 0 ≤ C)
    (hm : ∀ J : powersetCard n k, y ∈ J → ‖X.compound k J I‖ ≤ C)
    (r : Fin k → n) (hy : y ∈ Set.range r) :
    ‖(X.submatrix r (enumSub I)).det‖ ≤ C := by
  by_cases hr : Function.Injective r
  · let J := powersetCard.ofFinEmb _ _ ⟨r, hr⟩
    have hJ : (J : Set n) = Set.range r := powersetCard.coe_ofFinEmb _ _ _
    have hrange (a) : ∃ b, enumSub J b = r a := by
      change r a ∈ Set.range (enumSub J)
      rw [range_enumSub, hJ]
      exact Set.mem_range_self _
    choose f hf using hrange
    let e := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨fun a b h ↦ hr ((hf a).symm.trans ((congrArg _ h).trans (hf b))), rfl⟩)
    have hx : X.submatrix r (enumSub I) =
        (X.submatrix (enumSub J) (enumSub I)).submatrix e id := by
      ext a b
      rw [Matrix.submatrix_apply, ← hf]
      rfl
    rw [hx, Matrix.det_permute, norm_mul, norm_sign, one_mul]
    exact hm J (by rw [← hJ] at hy; exact hy)
  · obtain ⟨a, b, he, hne⟩ := Function.not_injective_iff.mp hr
    rw [det_zero_of_row_eq hne, norm_zero]
    · exact hC
    · funext j
      simp only [Matrix.submatrix_apply, he]

private lemma exchange (X : Matrix n n L) (I : powersetCard n k)
    (u : Fin k → L) (z : n → L)
    (hz : ∀ y, z y = (fun a ↦ X y (enumSub I a)) ⬝ᵥ u)
    {M : ℝ} (hzM : ∀ j, ‖z j‖ ≤ M)
    (y : n) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ J : powersetCard n k, y ∈ J → ‖X.compound k J I‖ ≤ C)
    (J : powersetCard n k) :
    ‖X.compound k J I‖ * ‖z y‖ ≤ k * (C * M) := by
  let A := X.submatrix (enumSub J) (enumSub I)
  let f a := X y (enumSub I a)
  have h : A.det * z y = (Aᵀ.cramer f) ⬝ᵥ (A *ᵥ u) := by
    rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_cramer, det_transpose,
        smul_dotProduct, hz]
    rfl
  change ‖A.det‖ * _ ≤ _
  rw [← norm_mul, h, dotProduct, ← nsmul_eq_mul, ← Fin.sum_const]
  refine norm_sum_le_of_le _ (fun a _ ↦ ?_)
  rw [norm_mul, cramer_transpose_apply]
  refine mul_le_mul ?_ ?_ (norm_nonneg _) hC
  · let r := Function.update (enumSub J : Fin k → n) a y
    have he : A.updateRow a f = X.submatrix r (enumSub I) := by
      ext b d
      simp only [updateRow_apply, submatrix_apply, r, Function.update_apply]
      split <;> rfl
    rw [he]
    exact minor_le X I y hC hm r ⟨a, Function.update_self ..⟩
  · have hh : z (enumSub J a) = (A *ᵥ u) a := hz _
    rw [← hh]
    exact hzM _

end

variable (B : Betti S c)

abbrev peak (v : S) (x : n → K) := (loc i B v).mag 0 x

lemma peak_pos (v : S) {x : n → K} (hx : x ≠ 0) : 0 < peak i B v x :=
  loc_pos i B v _ hx

lemma peak_attained (v : S) {x : n → K} (hx : x ≠ 0) :
    ∃ j, ‖obs i B v j x‖ = peak i B v x := by
  have : Nonempty n := by
    by_contra! h
    exact hx (Subsingleton.elim _ _)
  obtain ⟨j, hj⟩ := Finite.exists_max (fun j ↦ ‖obs i B v j x‖)
  exact ⟨j, le_antisymm (obs_le_zeroTime ..) (loc_le_zeroTime (norm_nonneg _) hj)⟩

variable {i B}

lemma NoBand.le_peak {a A : ℝ} {v : S} {x : n → K} (hx : x ≠ 0)
    (h : NoBand a A (fun j ↦ ‖obs i B v j x‖)) (y : n)
    (hy : exp (-A) * peak i B v x ≤ ‖obs i B v y x‖) :
    exp (-a) * peak i B v x ≤ ‖obs i B v y x‖ := by
  obtain ⟨j, hj⟩ := peak_attained i B v hx
  have hh := h y j (fun l ↦ (obs_le_zeroTime ..).trans_eq hj.symm)
    ((peak_pos i B v hx).trans_eq hj.symm)
  simp only [hj] at hh
  exact hh hy

private lemma exchange_le {k : ℕ} (v : S) {x : n → K} {b : Basis n K (n → K)}
    {I : powersetCard n k} (hx : ∀ j, b.repr x j ≠ 0 → j ∈ I.val)
    (y : n) {C : ℝ} (hC : 0 ≤ C)
    (hm : ∀ J : powersetCard n k, y ∈ J →
      ‖obs i (wedge B k) v J (compoundBasis k b I)‖ ≤
        C * peak i (wedge B k) v (compoundBasis k b I)) :
    ‖obs i B v y x‖ ≤ (k * C) * peak i B v x := by
  have he : x = ∑ a, b.repr x (enumSub I a) • b (enumSub I a) := by
    rw [sum_enumSub I (fun j ↦ b.repr x j • b j)]
    refine (b.sum_repr x).symm.trans (Finset.sum_subset (Finset.subset_univ _) ?_).symm
    intro j _ hj
    rw [not_not.mp (mt (hx j) hj), zero_smul]
  let X := B.eval i v (basisMat b)
  let u a := algebraMap K v.val.Completion (b.repr x (enumSub I a))
  have hx' j : obs i B v j x = (fun a ↦ X j (enumSub I a)) ⬝ᵥ u := by
    conv_lhs => rw [he]
    rw [map_sum, dotProduct]
    refine Finset.sum_congr rfl (fun a _ ↦ ?_)
    rw [map_smul, Algebra.smul_def, mul_comm]
    exact congrArg (· * u a) (obs_col i B v (basisMat b) j _)
  have hp := (compoundBasis k b).ne_zero I
  obtain ⟨J, hJ⟩ := peak_attained i (wedge B k) v hp
  have hp' := peak_pos i (wedge B k) v hp
  apply le_of_mul_le_mul_left _ hp'
  simp_rw [obs_wedge] at hm hJ
  have hh := exchange X I u _ hx' (fun j ↦ obs_le_zeroTime i B v j x) y
    (mul_nonneg hC hp'.le) hm J
  unfold X at hh
  rw [hJ] at hh
  exact hh.trans_eq (by ring)

/-! ### Comparing with the unweighted height -/

lemma ht_lower {x : n → K} (hx : x ≠ 0) {t : ℝ} (f : S → ℝ)
    (h : ∀ v, exp (f v) * peak i B v x ≤ (loc i B v).mag t x) :
    (sys i B).ht 0 x + (∑ v, v.val.weight * f v) ≤ (sys i B).ht t x := by
  rw [← le_sub_iff_add_le', TestSystem.ht_sub_ht]
  refine Finset.sum_le_sum (fun v _ ↦ mul_le_mul_of_nonneg_left ?_ v.val.weight_pos.le)
  have hh := Real.log_le_log (mul_pos (Real.exp_pos _) (peak_pos i B v hx)) (h v)
  rw [Real.log_mul (Real.exp_ne_zero _) (peak_pos i B v hx).ne', Real.log_exp] at hh
  exact le_sub_iff_add_le.mpr hh

lemma ht_zero_lower (i : RootI K) (B : Betti S c) : ∃ C, ∀ x, -C ≤ (sys i B).ht 0 x := by
  obtain ⟨C, -, hC⟩ := (sys i B).ht_compare 0
  exact ⟨C, fun x ↦ ((abs_le.mp (hC x)).1).trans (sub_le_self _ (projHt_nonneg x))⟩

private lemma thin {x : n → K} (hx : x ≠ 0) {v : S} {t : ℝ} (ht : 0 ≤ t)
    (hw : ∀ u j, 0 ≤ B.wt u j)
    (hn : NoBand (1/2 * t) (2 * t) (fun j ↦ ‖obs i B v j x‖))
    (hc : (sys i B).ht t x < (sys i B).ht 0 x + v.val.weight * (1/2 * t))
    (j : n) (hj : 1 ≤ B.wt v j) :
    ‖obs i B v j x‖ ≤ exp (-(2 * t)) * peak i B v x := by
  classical
  by_contra! h
  have hv := hn.le_peak hx j h.le
  apply hc.not_ge
  let f (u : S) := if u = v then 1/2 * t else 0
  rw [show v.val.weight * (1/2 * t) = ∑ u, u.val.weight * f u by simp [f, mul_ite]]
  apply ht_lower hx
  intro u
  unfold f
  split
  · next he =>
      subst u
      refine le_trans ?_ ((mul_le_mul_of_nonneg_left hv (Real.exp_pos _).le).trans
        (obs_le i B v j x t))
      rw [← mul_assoc, ← Real.exp_add]
      apply mul_le_mul_of_nonneg_right _ (peak_pos i B v hx).le
      rw [Real.exp_le_exp]
      linear_combination mul_le_mul_of_nonneg_right hj ht
  · obtain ⟨l, hl⟩ := peak_attained i B u hx
    rw [← hl]
    exact (mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr (mul_nonneg (hw _ _) ht))
      (norm_nonneg _)).trans (obs_le i B u l x t)

variable {t : ℕ → ℝ} {F : CmpFamily K}

section
variable [Gauge.MinkowskiLaws.{0,0}]

private lemma Run.le_of_repr {α : ℕ → ℝ} (r : Run i B t α)
    {x : n → K} {s : ℕ} {j} (hne : (r.b s).repr x j ≠ 0) :
    (sys i B).minimum (t s) (r.e j).val ≤ (sys i B).ht (t s) x := by
  rw [TestSystem.minimum_eq]
  refine ((sys i B).discrete _).minimum_le_of_repr ((r.b s).reindex r.e)
    (fun _ ↦ (Set.mem_univ _)) ?_ (Set.mem_univ _) ?_
  · intro q
    rw [Basis.reindex_apply, r.minimizes s, Equiv.apply_symm_apply, TestSystem.minimum_eq]
  · simpa using hne

variable [GeometryResults]

private lemma no_tilt_low (key : Keys i F) (hc : F.mem c)
    (hw : ∀ u j, 0 ≤ B.wt u j)
    {v : S} (hv : Allowed c v) {y} (hy : 1 ≤ B.wt v y)
    (ht : Tendsto t atTop atTop)
    {x : ℕ → n → K} (hx : ∀ s, x s ≠ 0)
    (low : ∀ δ, 0 < δ → ∀ᶠ s in atTop, (sys i B).ht (t s) (x s) ≤ δ * t s)
    (row : ∀ s, exp (-(t s)) * peak i B v (x s) ≤ ‖obs i B v y (x s)‖) :
    False := by
  obtain ⟨φ, hφ, α, hα⟩ := GeometryResults.profile (sys i B) ht
  obtain ⟨r⟩ := Run.nonempty hα
  let s₀ := Finset.univ.filter (fun j ↦ r.slope j ≤ 0)
  let k := s₀.card
  let I : powersetCard n k := ⟨s₀, rfl⟩
  have mem j : j ∈ I.val ↔ r.slope j ≤ 0 := by simp [I, s₀]
  have cut : r.Cut I :=
    ⟨0, fun j ↦ (mem j).mp, fun j hj ↦ not_le.mp (mt (mem j).mpr hj)⟩
  have nonpos : r.pw I ≤ 0 := Finset.sum_nonpos (fun j hj ↦ (mem j).mp hj)
  have band := r.noBand key hc cut hv (show (0 : ℝ) < 1/2 by norm_num) 2
  have supp : ∀ᶠ s in atTop, ∀ j, (r.b s).repr (x (φ s)) j ≠ 0 → j ∈ I.val := by
    refine eventually_all.mpr (fun j ↦ ?_)
    by_cases hj : j ∈ I.val
    · exact Eventually.of_forall (fun _ _ ↦ hj)
    obtain ⟨δ, hδ, hδ'⟩ := exists_between (not_le.mp (mt (mem j).mpr hj))
    filter_upwards [(r.rate j).lower hδ', hφ.tendsto_atTop.eventually (low δ hδ)] with
      s h1 h2 h3
    exact False.elim (h1.not_ge ((r.le_of_repr h3).trans h2))
  obtain ⟨C, hC⟩ := ht_zero_lower i (wedge B k)
  have hup := ((r.rate_pl I).add_const C).upper (nonpos.trans_lt
    (mul_pos v.val.weight_pos (show (0 : ℝ) < 1/2 by norm_num)))
  obtain ⟨s, hsupp, hn, hc', ht₀, ht'⟩ := (supp.and (band.and (hup.and
    ((hα.times.eventually (eventually_ge_atTop 0)).and
     ((Real.tendsto_exp_atTop.comp hα.times).eventually
       (eventually_gt_atTop (k : ℝ))))))).exists
  have hk : (k : ℝ) * exp (-(2 * (t ∘ φ) s)) < exp (-((t ∘ φ) s)) := by
    refine (mul_lt_mul_of_pos_right ht' (Real.exp_pos _)).trans_eq ?_
    rw [Function.comp_apply, ← Real.exp_add]
    congr 1
    ring
  exact (mul_lt_mul_of_pos_right hk (peak_pos i B v (hx (φ s)))).not_ge
    ((row (φ s)).trans (exchange_le v hsupp y (Real.exp_pos _).le (by
      intro J hJ
      refine thin (r.pl_ne I s) ht₀ ?_ hn ?_ J ?_
      · intro u M
        rw [wt_wedge]
        exact Finset.sum_nonneg (fun j _ ↦ hw u j)
      · rw [mul_assoc] at hc'
        linear_combination hc' + (hC (r.pl I s))
      · rw [wt_wedge]
        exact hy.trans (Finset.single_le_sum (fun j _ ↦ hw v j) hJ))))
end

/-! ### Liouville estimate at allowed rows -/

section
open scoped Classical
variable {v : S}

private lemma sole_exists (i : RootI K) (B : Betti S c)
    (hv : Allowed c v) (y : n) :
    ∃ D : Betti S c, (∀ u j, D.wt u j = if u = v ∧ j = y then 1 else 0) ∧
      (∀ u j, obs i D u j = obs i B u j) := by
  refine ⟨{
    r := B.r
    unit := B.unit
    wt u j := if u = v ∧ j = y then 1 else 0
    compat := ?_ }, fun _ _ ↦ rfl, fun _ _ ↦ rfl⟩
  intro p w
  rcases hv with h | h
  · have hne : S.fin p ≠ v := by rintro rfl; simp at h
    intro j k hjk
    simp [hne] at hjk
  · subst c
    rw [Comparison.mat_one, transpose_one, mul_one, mul_nonsing_inv _
      ((isUnit_iff_isUnit_det _).mp (B.unit_r_map _ _))]
    exact RespectsWeight.one

private lemma sole_ht {y : n}
    (h : ∀ u j, B.wt u j = if u = v ∧ j = y then 1 else 0)
    {x : n → K} (hx : x ≠ 0) {t : ℝ}
    (hy : ‖obs i B v y x‖ = exp (-t) * peak i B v x) :
    (sys i B).ht t x ≤ (sys i B).ht 0 x := by
  have hloc u : (loc i B u).mag t x ≤ exp 0 * peak i B u x := by
    rw [Real.exp_zero, one_mul]
    refine loc_le (peak_pos i B u hx).le (fun j ↦ ?_)
    rw [h]
    split
    · next hh =>
        obtain ⟨rfl,rfl⟩ := hh
        rw [hy, one_mul, ← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
    · rw [zero_mul, Real.exp_zero, one_mul]
      exact obs_le_zeroTime ..
  simpa only [mul_zero, Finset.sum_const_zero, add_zero] using TestSystem.ht_le_of_marked
    (A := sys i B) (B := sys i B) (t := t) (u := 0) (C := fun _ ↦ 0) hx hloc

private lemma peak_eq {D : Betti S c} (h : ∀ u j, obs i D u j = obs i B u j)
    (u : S) (x : n → K) : peak i D u x = peak i B u x := by
  refine le_antisymm (loc_le_zeroTime (Tests.mag_nonneg ..) (fun j ↦ ?_))
    (loc_le_zeroTime (Tests.mag_nonneg ..) (fun j ↦ ?_))
  · rw [h]
    exact obs_le_zeroTime ..
  · rw [← h]
    exact obs_le_zeroTime ..

variable [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]

/-- At an allowed place no row, if nonzero, can be smaller relative
to the other rows than exponentially in ordinary height. -/
lemma intensity (B : Betti S c) (key : Keys i F) (hc : F.mem c)
    (hv : Allowed c v) (y : n) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, obs i B v y x ≠ 0 →
      exp (-(C * (projHt x + 1))) * peak i B v x ≤ ‖obs i B v y x‖ := by
  obtain ⟨D, hw, ho⟩ := sole_exists i B hv y
  simp_rw [← peak_eq ho, ← ho]
  by_contra! h
  choose x hn hl using fun s : ℕ ↦ h (s + 1) (by positivity)
  have hx s : x s ≠ 0 := by
    intro he
    exact hn s (by rw [he, _root_.map_zero])
  let t s := -log (‖obs i D v y (x s)‖ / peak i D v (x s))
  have row s : ‖obs i D v y (x s)‖ = exp (-(t s)) * peak i D v (x s) := by
    have hp := peak_pos i D v (hx s)
    unfold t
    rw [neg_neg, Real.exp_log (div_pos (norm_pos_iff.mpr (hn s)) hp),
      div_mul_cancel₀ _ hp.ne']
  have lb s : ((s : ℕ) + 1 : ℝ) * (projHt (x s) + 1) < t s := by
    have hh := hl s
    rw [row s, mul_lt_mul_iff_of_pos_right (peak_pos i D v (hx s)),
      Real.exp_lt_exp, neg_lt_neg_iff] at hh
    exact hh
  refine no_tilt_low (B := D) key hc ?_ hv (y := y) ?_ (t := t) ?_ hx ?_ (fun s ↦ (row s).ge)
  · intro u j
    rw [hw]
    split <;> positivity
  · simp [hw]
  · apply tendsto_atTop_mono _ tendsto_natCast_atTop_atTop
    intro s
    exact (le_add_of_nonneg_right zero_le_one).trans ((le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_left (projHt_nonneg (x s)))).trans (lb s).le)
  · obtain ⟨C, -, hC⟩ := (sys i D).ht_compare 0
    intro δ hδ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop (max 1 C / δ))] with s hs
    have hd : max 1 C ≤ δ * (s + 1 : ℝ) :=
      (div_le_iff₀' hδ).mp (hs.trans (le_add_of_nonneg_right zero_le_one))
    obtain ⟨hd₁, hdC⟩ := max_le_iff.mp hd
    refine (sole_ht hw (hx s) (row s)).trans ?_
    linear_combination (abs_le.mp (hC (x s))).2 + hdC +
      mul_le_mul_of_nonneg_right hd₁ (projHt_nonneg (x s)) +
      mul_le_mul_of_nonneg_left (lb s).le hδ.le

end

/-- No nonzero reading is smaller by a factor worse than exp(-h). -/
def Bright (i : RootI K) (B : Betti S c) (x : n → K) (v : S) (h : ℝ) : Prop :=
  ∀ j, obs i B v j x ≠ 0 → exp (-h) * peak i B v x ≤ ‖obs i B v j x‖

section
variable [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]

lemma Run.bright {α : ℕ → ℝ} (r : Run i B t α)
    (key : Keys i F) (hc : F.mem c)
    {k : ℕ} {I : powersetCard n k} (cut : r.Cut I)
    {a : ℝ} (ha : 0 < a) :
    ∀ᶠ s in atTop, ∀ v : S, Allowed c v →
      Bright i (wedge B k) (r.pl I s) v (a * t s) := by
  simp only [Bright, eventually_all]
  intro v hv y
  obtain ⟨C, hC, hI⟩ := intensity (wedge B k) key (F.compound _ hc) (hv.compound k) y
  obtain ⟨D, -, hD⟩ := (sys i (wedge B k)).ht_compare_linear
  obtain ⟨p, hp⟩ := exists_gt (r.pw I)
  filter_upwards [r.noBand key hc cut hv ha (C * (p + D + 1)),
    (r.rate_pl I).upper hp, r.profile.times.eventually (eventually_ge_atTop 1)] with
    s hn ht ht₁
  intro hy
  refine hn.le_peak (r.pl_ne I s) y (le_trans ?_ (hI _ hy))
  refine mul_le_mul_of_nonneg_right (Real.exp_le_exp.mpr ?_)
    (peak_pos i _ _ (r.pl_ne I s)).le
  rw [neg_le_neg_iff, mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ hC.le
  linear_combination (abs_le.mp (hD _ ht₁ (r.pl I s))).1 + ht.le + ht₁

/-! ### Finishing the case where all places are allowed -/

/-- Every potential limit of the shortest-line slope is bounded above
by the rates along sequences bright at a specified set of places. -/
def Controls (i : RootI K) (B : Betti S c) (P : S → Prop) : Prop :=
  ∀ u β, Rate u (fun s ↦ (sys i B).minimum (u s) 0) β →
    ∀ t γ (x : ℕ → n → K), Rate t (fun s ↦ (sys i B).ht (t s) (x s)) γ → (∀ s, x s ≠ 0) →
      (∀ a, 0 < a → ∀ᶠ s in atTop, ∀ v, P v → Bright i B (x s) v (a * t s)) → β ≤ γ

lemma convergence_of_controls
    (B : Betti S c) (key : Keys i F) (hc : F.mem c)
    (P : S → Prop) (hp : ∀ v, P v → Allowed c v)
    (h : ∀ k, Controls i (wedge B k) P) :
    (sys i B).Converges := by
  apply convergence_of_cut
  intro t α r k I cut u β hβ
  exact h k u β hβ t _ _ (r.rate_pl I) (r.pl_ne I) fun _ ha ↦
    (r.bright key hc cut ha).mono (fun _ hb v hv ↦ hb v (hp _ hv))

end

lemma remove_loss {a b : ℝ} (S : Marks K) (h : ∀ δ, 0 < δ → a ≤ b + S.mass * δ) :
    a ≤ b := by
  by_contra! hn
  obtain ⟨δ, hδ, hδ'⟩ := exists_between (div_pos (sub_pos.mpr hn) (mass_pos S))
  rw [lt_div_iff₀' (mass_pos S), lt_sub_iff_add_lt'] at hδ'
  exact hδ'.not_ge (h δ hδ)

private lemma max_active (i : RootI K) (B : Betti S c) (v : S) {x : n → K} (hx : x ≠ 0) :
    ∃ j, obs i B v j x ≠ 0 ∧ ∀ l, obs i B v l x ≠ 0 → B.wt v l ≤ B.wt v j := by
  obtain ⟨j, hj⟩ := peak_attained i B v hx
  exact Set.exists_max_image {l | obs i B v l x ≠ 0} (B.wt v) (Set.toFinite _)
    ⟨j, norm_pos_iff.mp (hj.symm ▸ peak_pos i B v hx)⟩

section
variable [GeometryResults]

private lemma bright_estimate {u : ℕ → ℝ} {β : ℝ}
    (hβ : Rate u (fun s ↦ (sys i B).minimum (u s) 0) β)
    {x : n → K} (hx : x ≠ 0) {t a : ℝ} (ht : 0 ≤ t)
    (hb : ∀ v, Bright i B x v (a * t)) :
    (sys i B).ht 0 x + (β - S.mass * a) * t ≤ (sys i B).ht t x := by
  choose y hy hmax using fun v ↦ max_active i B v hx
  let d := ∑ v, v.val.weight * B.wt v (y v)
  have hβd : β ≤ d := by
    apply hβ.mono ((Rate.slope hβ.times d).add_const ((sys i B).ht 0 x))
    filter_upwards [hβ.pos] with s hs
    refine (GeometryResults.shortest _ _ hx).trans ?_
    dsimp only [d]
    rw [add_comm, Finset.sum_mul]
    simp_rw [mul_assoc]
    refine TestSystem.ht_le_of_marked hx (fun v ↦ ?_)
    have hp := peak_pos i B v hx
    refine loc_le (mul_pos (Real.exp_pos _) hp).le (fun j ↦ ?_)
    by_cases hj : obs i B v j x = 0
    · rw [hj, norm_zero, mul_zero]
      exact mul_nonneg (Real.exp_pos _).le hp.le
    · exact mul_le_mul (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (hmax v _ hj) hs.le))
        (obs_le_zeroTime ..) (norm_nonneg _) (Real.exp_pos _).le
  refine le_trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_right (sub_le_sub hβd le_rfl) ht)) ?_
  have he : (d - S.mass * a) * t = ∑ v, v.val.weight * (B.wt v (y v) * t + -(a * t)) := by
    simp_rw [mul_add, mul_neg, ← mul_assoc]
    rw [Finset.sum_add_distrib, Finset.sum_neg_distrib,
      ← Finset.sum_mul, ← Finset.sum_mul, ← Finset.sum_mul, sub_mul]
    rfl
  rw [he]
  refine ht_lower hx _ (fun v ↦ ?_)
  rw [Real.exp_add, mul_assoc]
  exact (mul_le_mul_of_nonneg_left (hb v _ (hy v)) (Real.exp_pos _).le).trans
    (obs_le i B v (y v) x t)

lemma controls_all (i : RootI K) (B : Betti S c) : Controls i B (fun _ ↦ True) := by
  intro u β hβ t γ x hγ hx hb
  refine remove_loss S (fun a ha ↦ ?_)
  rw [← sub_le_iff_le_add]
  obtain ⟨C, hC⟩ := ht_zero_lower i B
  apply ((Rate.slope hγ.times _).add_const (-C)).mono hγ
  filter_upwards [hγ.pos, hb a ha] with s hs hs'
  rw [add_comm]
  exact (add_le_add (hC (x s)) le_rfl).trans
    (bright_estimate hβ (hx s) hs.le (fun v ↦ hs' v True.intro))
end

lemma converge_trivial [Gauge.MinkowskiLaws.{0,0}] [GeometryResults]
    (key : ∀ (n : Type) [Fintype n] [DecidableEq n], Key i (1 : Comparison K n)) :
    BettiConverge i S (1 : Comparison K n) := by
  intro B
  have key' : Keys i (CmpFamily.trivial K) := by
    intro d _ _ cmp hc
    rw [(CmpFamily.trivial_mem cmp).mp hc]
    exact key d
  exact convergence_of_controls B key' rfl (fun _ ↦ True)
    (fun _ _ ↦ Or.inr rfl) (fun _ ↦ controls_all i _)

/-! ### Algebraic proxy -/

private lemma expand_rows {F L V : Type} [Field F] [Field L] [Algebra F L]
    [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (T : Tests F L V) (hT : T.Spans) :
    ∃ T' : Tests F L V, T'.Spans ∧ T'.DefinedOver ⊥ ∧ T'.Pulls T LinearMap.id ∧
      ∀ j, ∃ k, T'.wt j = T.wt k ∧ ∀ x, T.row k x = 0 → T'.row j x = 0 := by
  let b (k) := Module.finBasis F (LinearMap.range (T.row k))
  let T' : Tests F L V := {
    ι := (k : T.ι) × Fin (finrank F (LinearMap.range (T.row k)))
    row j := Algebra.linearMap F L ∘ₗ (b j.1).coord j.2 ∘ₗ (T.row j.1).rangeRestrict
    wt j := T.wt j.1 }
  have pull : T'.Pulls T LinearMap.id := by
    intro k
    have he : T.row k = ∑ r, (b k r).val • T'.row ⟨k, r⟩ := by
      ext x
      have hx := congrArg Subtype.val ((b k).sum_repr ((T.row k).rangeRestrict x)).symm
      rw [Submodule.coe_sum] at hx
      rw [LinearMap.sum_apply]
      refine hx.trans (Finset.sum_congr rfl (fun r _ ↦ ?_))
      rw [Submodule.coe_smul_of_tower, Algebra.smul_def, LinearMap.smul_apply, smul_eq_mul,
        mul_comm]
      rfl
    rw [LinearMap.comp_id, he]
    exact Submodule.sum_mem _ (fun r _ ↦
      Submodule.smul_mem _ _ (T'.row_mem_flag ⟨k, r⟩))
  refine ⟨T', ?_, ?_, pull, ?_⟩
  · refine top_unique (hT.ge.trans (Submodule.span_le.mpr ?_))
    rintro _ ⟨k, rfl⟩
    have hflag : T'.flag (T.wt k) ≤ Submodule.span L (Set.range T'.row) :=
      Tests.flag_le_iff.mpr (fun j _ ↦ Submodule.subset_span (Set.mem_range_self j))
    exact hflag (pull k)
  · rintro ⟨k, r⟩ x
    exact IntermediateField.mem_bot.mpr ⟨(b k).coord r ((T.row k).rangeRestrict x), rfl⟩
  · rintro ⟨k, r⟩
    refine ⟨k, rfl, fun x hx ↦ ?_⟩
    have h : (T.row k).rangeRestrict x = 0 := Subtype.ext hx
    change algebraMap F L ((b k).coord r ((T.row k).rangeRestrict x)) = 0
    rw [h, map_zero, map_zero]

private lemma proxy_row (i : RootI K) (B : Betti S c) (v : S) :
    ∃ (T' : Tests K v.val.Completion (n → K)) (C : ℝ), T'.Spans ∧ T'.DefinedOver ⊥ ∧
      T'.Pulls (loc i B v) LinearMap.id ∧
      ∀ (x) (r : ℝ), 0 ≤ r → (v.val.IsInf → Bright i B x v r) →
        ∀ time, T'.mag time x ≤ exp (C + r) * (loc i B v).mag time x := by
  by_cases hv : v.val.IsInf
  · obtain ⟨T', hs, hd, hp, hw⟩ := expand_rows (loc i B v) ((sys i B).spans v)
    choose c' hc using fun j ↦ ((sys i B).spans v).bound 0 (T'.row j)
    obtain ⟨C, hC⟩ := Finite.exists_le c'
    refine ⟨T', C, hs, hd, hp, fun x r _ hb t ↦ ?_⟩
    have hn : 0 ≤ exp (C + r) * (loc i B v).mag t x :=
      mul_nonneg (Real.exp_pos _).le (Tests.mag_nonneg ..)
    refine Tests.mag_le hn (fun j ↦ ?_)
    obtain ⟨k, he, hk⟩ := hw j
    by_cases hz : obs i B v k x = 0
    · rw [hk x hz, norm_zero, mul_zero]
      exact hn
    have hpx : peak i B v x ≤ exp r * ‖obs i B v k x‖ := by
      have h := hb hv k hz
      rwa [Real.exp_neg, inv_mul_le_iff₀ (Real.exp_pos _)] at h
    have hrow : ‖T'.row j x‖ ≤ exp (C + r) * ‖obs i B v k x‖ := by
      rw [Real.exp_add, mul_assoc]
      exact (hc j x).trans (mul_le_mul (Real.exp_le_exp.mpr (hC j)) hpx
        (Tests.mag_nonneg ..) (Real.exp_pos _).le)
    rw [he]
    refine (mul_le_mul_of_nonneg_left hrow (Real.exp_pos _).le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (obs_le i B v k x t) (Real.exp_pos _).le
  · refine ⟨loc i B v, 0, (sys i B).spans v, ?_, Tests.Pulls.refl _, fun x r hr _ t ↦
      le_mul_of_one_le_left (Tests.mag_nonneg ..)
        (Real.one_le_exp (add_nonneg le_rfl hr))⟩
    induction v using S.elim with
    | arch _ => simp at hv
    | nonarch p =>
      refine (Tests.ofMatrix_definedOver (B.test i (S.fin p)) _).mpr (fun j k ↦ ?_)
      rw [← B.map_finiteTest_test]
      exact IntermediateField.mem_bot.mpr ⟨_, rfl⟩

lemma controls_arch [GeometryResults] (i : RootI K) (B : Betti S c)
    (proxy : AllConverge (⊥ : LocalCoeff S)) :
    Controls i B (fun v ↦ v.val.IsInf) := by
  intro u β hβ t γ x hγ hx hb
  have : Nonempty n := by
    by_contra! hn
    exact hx 0 (Subsingleton.elim _ _)
  have hn : 0 < Fintype.card n := Fintype.card_pos
  choose T C hs hd hp hw using proxy_row i B
  let A : TestSystem S n := ⟨T, hs⟩
  obtain ⟨α, hα⟩ := proxy n A hd
  have ha {z : ℕ → ℝ} (hz : Tendsto z atTop atTop) :
      Rate z (fun s ↦ A.minimum (z s) 0) (α 0) :=
    ⟨hz, (hα 0 hn).comp hz⟩
  have hβα : β ≤ α 0 := by
    obtain ⟨D, hD⟩ := (show A.Pulls (sys i B) LinearMap.id from hp).ht_le
    refine hβ.mono ((ha hβ.times).add_const D) ?_
    filter_upwards [hβ.pos] with s hu
    let e := Fintype.equivFin n
    obtain ⟨b, hb⟩ := GeometryResults.minimizing A (u s) e
    have h0 := hb (e.symm ⟨0, hn⟩)
    rw [Equiv.apply_symm_apply] at h0
    change _ = A.minimum (u s) 0 at h0
    rw [← h0]
    exact (GeometryResults.shortest _ _ (b.ne_zero _)).trans
      (hD _ hu.le _ (b.ne_zero _))
  refine hβα.trans (remove_loss S (fun δ hδ ↦ ?_))
  let D := ∑ v, v.val.weight * C v
  refine (ha hγ.times).mono ((hγ.add_const D).add (Rate.slope hγ.times _)) ?_
  filter_upwards [hγ.pos, hb δ hδ] with s ht hb
  refine (GeometryResults.shortest _ _ (hx s)).trans ?_
  have h := TestSystem.ht_le_of_marked (A := A) (B := sys i B) (t := t s) (u := t s)
    (C := fun v ↦ C v + δ * t s) (hx s)
    (fun v ↦ hw v _ _ (mul_pos hδ ht).le (hb v) _)
  simp_rw [mul_add] at h
  rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Marks.mass,
    ← mul_assoc, ← add_assoc] at h
  exact h

theorem assemblyStep [GeometryResults] [Gauge.MinkowskiLaws.{0,0}] : Reduction where
  trivial _ _ key _ _ _ := converge_trivial key
  general i _ _ key proxy _ _ _ _ hc B :=
    convergence_of_controls B key hc (fun v ↦ v.val.IsInf)
      (fun _ hv ↦ Or.inl hv) (fun _ ↦ controls_arch i _ proxy)

end OAI.NumberTheory.Transcendence.CurvePeriods.Reduction
