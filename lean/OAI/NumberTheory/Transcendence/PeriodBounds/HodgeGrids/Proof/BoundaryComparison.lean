module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeGrids.Proof.SignDiamond
import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Helpers.Realify

/-!
# Boundary comparisons

G7 coincidence estimates. integral realification
argument adapted (modified) from `SurfaceMetric.FourStep`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence

open Matrix Filter Topology LimitStates OAI.NumberTheory.Transcendence.Schanuel.MovingFlags

variable [Digit]

/-! ### Digit margins -/

section

variable {z : ℂ} {n : ℕ}

private lemma denom_ne : (Digit.val : ℂ)^n ≠ 0 :=
  pow_ne_zero _ (by exact_mod_cast Digit.prime.pos.ne')

private lemma gaussian_iff :
    Gaussian n z ↔ ∃ a b : ℤ, (Digit.val : ℂ)^n * z = a + b * Complex.I := by
  simp only [Gaussian, eq_div_iff denom_ne, mul_comm z]

private lemma Gaussian.cast (a : ℤ) : Gaussian n a :=
  gaussian_iff.mpr ⟨(Digit.val : ℤ)^n * a, 0, by simp⟩

private lemma Gaussian.zero : Gaussian n 0 := by simpa using Gaussian.cast (n := n) 0

private lemma Gaussian.one : Gaussian n 1 := by simpa using Gaussian.cast (n := n) 1

private lemma Gaussian.neg (h : Gaussian n z) : Gaussian n (-z) := by
  obtain ⟨a,b,e⟩ := gaussian_iff.mp h
  exact gaussian_iff.mpr ⟨-a, -b, by rw [mul_neg,e]; push_cast; ring⟩

private lemma Gaussian.mono (h : Gaussian n z) {m} (le : n ≤ m) : Gaussian m z := by
  obtain ⟨p,rfl⟩ := Nat.exists_eq_add_of_le' le
  obtain ⟨a,b,e⟩ := gaussian_iff.mp h
  exact gaussian_iff.mpr ⟨(Digit.val : ℤ)^p * a, (Digit.val : ℤ)^p * b,
    by rw [pow_add,mul_assoc,e]; push_cast; ring⟩

variable {g : Matrix Bool Bool ℂ}

private lemma after (h : ∀ i j, Gaussian n (g i j)) :
    integralAfter (Digit.val^n) (realify g) := by
  rw [integralAfter, ← realify_smul]
  let M := ((Digit.val^n : ℕ) : ℝ) • g
  suffices ∀ i j, ∃ z : ℤ, (z : ℝ) = realify M i j by
    choose t ht using this
    exact ⟨Matrix.of t, Matrix.ext ht⟩
  rintro ⟨i,a⟩ ⟨j,b⟩
  obtain ⟨r,s,e⟩ := gaussian_iff.mp (h i j)
  have e' : M i j = r + s * Complex.I := by
    simp only [M, Matrix.smul_apply, Complex.real_smul]; push_cast; exact e
  cases a <;> cases b <;> simp [realify,e']
  exact ⟨-s, by simp⟩

private lemma margin_of_entries (hg : g.det ≠ 0)
    (h : ∀ i j, Gaussian n (g i j)) (k : ∀ i j, Gaussian n (g⁻¹ i j)) :
    Margin (realify g) n := by
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr (realify_det_ne hg)), after h, ?_⟩
  rw [← realify_inv]
  exact after k

private lemma both (hg : g.det ≠ 0)
    (h : ∀ i j, Gaussian n (g i j)) (k : ∀ i j, Gaussian n (g⁻¹ i j)) :
    Both g n := by
  refine ⟨(isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hg), margin_of_entries hg h k,
    margin_of_entries ?_ (fun i j => k j i) ?_⟩
  · rw [det_transpose, det_nonsing_inv, Ring.inverse_eq_inv]; exact inv_ne_zero hg
  · rw [← transpose_nonsing_inv, nonsing_inv_nonsing_inv _ (isUnit_iff_ne_zero.mpr hg)]
    exact fun i j => h j i

private lemma Gaussian.paid (h : Gaussian n z) : Both (upper z) n := by
  refine both (Vec.vet_upper z) ?_ ?_
  · rintro (_|_) (_|_)
    · exact one
    · exact h
    · exact zero
    · exact one
  · rw [Vec.upper_inv]
    rintro (_|_) (_|_)
    · exact one
    · exact h.neg
    · exact zero
    · exact one

theorem prices : Prices where
  basis := by
    refine both (by rw [frame_two, Vec.two_det]; norm_num) ?_ ?_
    · rintro (_|_) (_|_)
      · exact Gaussian.zero
      all_goals exact Gaussian.one
    · have e : frame⁻¹ = Vec.twoByTwo (-1) 1 1 0 :=
        inv_eq_right_inv (by rw [frame_two, Vec.two_mul]; simp [Vec.two_one])
      rw [e]
      rintro (_|_) (_|_)
      · exact Gaussian.one.neg
      · exact Gaussian.one
      · exact Gaussian.one
      · exact Gaussian.zero
  shear := Gaussian.paid
  enlarged {k z} hk hz := by
    obtain ⟨n,hn,h⟩ := hz
    apply Gaussian.paid
    apply h.mono
    have d : 1 < (Digit.val : ℝ) := by exact_mod_cast Digit.prime.one_lt
    have e : (n : ℝ) ≤ 5 * Real.log k / Real.log Digit.val := by
      apply (le_div_iff₀ Digit.log_base_pos).mpr
      rw [← Real.log_pow]
      refine (Real.log_le_log (by positivity) hn).trans ?_
      rw [Real.log_pow]
      norm_num
      gcongr
      · exact Real.log_nonneg (by linarith)
      · norm_num
    unfold margin
    exact_mod_cast e.trans (Nat.le_ceil _)
end

/-! ### Speed -/

variable {α : Type} {B : Batch α} {t : Therm} {K : LogScale B.U}
  {x y z : ComplexBandFamily B t Unit}

private lemma lip [StateLaws] {A : Arena} [A.FlagInterpolation] [A.Fold]
    {a b : ComplexState A t Unit} {C} (h : ShearBound a b C) (z w) :
    dist (a.graphValue b z) (a.graphValue b w) ≤ C * dist z w := by
  rw [dist_eq_norm_sub z, StateSpace.graphValue, StateSpace.graphValue]
  conv_lhs =>
    rw [show z = w + (z - w) by abel, Vec.upper_add, StateSpace.wire_mul (Vec.vet_upper _) (Vec.vet_upper _),
      (StateSpace.isometry_wire (Vec.vet_upper _)).dist_eq]
  exact h.2 _

omit [Digit] in
private lemma clears (C : ℝ) :
    Tendsto (fun k : ℝ => Real.exp (C * k) * Real.exp (-(k ^ (3 / 2 : ℝ)))) atTop (𝓝 0) := by
  have q := (tendsto_atTop_add_const_right _ (-C)
    (tendsto_rpow_atTop (by norm_num : (0:ℝ) < 1 / 2))).atTop_mul_atTop₀ tendsto_id
  refine (Real.tendsto_exp_neg_atTop_nhds_zero.comp q).congr' ?_
  filter_upwards [eventually_gt_atTop 0] with k hk
  dsimp
  rw [← Real.exp_add, show (3 / 2 : ℝ) = 1 / 2 + 1 by norm_num, Real.rpow_add_one hk.ne']
  congr 1; ring

variable [FullBandLaws] [B.VanishingBatch]

lemma still {C : ℝ} (h : ∀ᶠ i in B.U, ShearBound (x i) (y i) (Real.exp (C * K.height i))) :
    Still K x y := by
  rintro f g ⟨R,b⟩
  have q := ((clears C).comp K.grows).const_mul R
  rw [mul_zero] at q
  apply squeeze_zero' (.of_forall fun _ => dist_nonneg) _ q
  filter_upwards [h,b] with i hi bound
  exact (lip hi (f i) (g i)).trans
    ((mul_le_mul_of_nonneg_left bound hi.1).trans_eq (mul_left_comm ..))

lemma edge (h : ∃ C, (x.asPair y).Speed K C) : Still K x y := by
  obtain ⟨C,hC⟩ := h
  apply still (C := C)
  exact hC.mono fun _ hi => Vec.pair_shear hi

variable {P : PairGauge} {r : GridRateBounds}

/-- Speed comparison on a product. -/
lemma across_still (ac : Across P B t r)
    {I : Type} [Fintype I] [DecidableEq I] {f : I → ComplexBandFamily B t Unit}
    (hf : ∀ i, (f i).Good) (rate : ∃ C, (BandFamily.cfamily f).Speed K C) {p q} (hne : p ≠ q) :
    Still K (f p) (f q) := by
  obtain ⟨C,hC⟩ := rate
  apply still (C := C)
  filter_upwards [eventually_all.mpr (fun i => (hf i).ready), hC] with i ha hb
  exact (ac i).shear ha hb hne

lemma trine_still (ac : Across P B t r) (hx : x.Good) (hy : y.Good) (hz : z.Good)
    (tri : JointLocality K x y z) (s : Bool) :
    Still K (cold s x y) (hot s x y) ∧ Still K (cold s x z) (hot s x z) := by
  have g : ∀ i, BandFamily.Good (![x,y,z] i) := by
    intro i; fin_cases i
    · exact hx
    · exact hy
    · exact hz
  have all (p q : Fin 3) : p ≠ q → Still K (![x,y,z] p) (![x,y,z] q) :=
    across_still ac (f := ![x,y,z]) g tri
  cases s
  · exact ⟨all 1 0 (by decide), all 2 0 (by decide)⟩
  · exact ⟨all 0 1 (by decide), all 0 2 (by decide)⟩

/-! ### Macroscopic comparisons

Triangle in the root-scale distance as
`OAI.NumberTheory.Transcendence.Schanuel.EllipticTest.Root` (`Raw.distRoot_triangle`, adapted).
-/

section

omit [Digit] [FullBandLaws] in
private lemma triangle (s : Scale α) {f g h : α → ℝ}
    (hf : ∀ i, 0 ≤ f i) (hg : ∀ i, 0 ≤ g i) (hh : ∀ i, 0 ≤ h i) (tri : ∀ i, f i ≤ g i + h i) :
    rooted (s.eval fun i => f i ^ 2) ≤ rooted (s.eval fun i => g i ^ 2) +
      rooted (s.eval fun i => h i ^ 2) := by
  rw [rooted_sq _ hf, rooted_sq _ hg, rooted_sq _ hh, ← trim_add]
  apply trim_mono
  exact .of_forall fun i => (mul_le_mul_of_nonneg_left (tri i)
    (Real.sqrt_nonneg (s.weight i))).trans_eq (mul_add ..)

omit [B.VanishingBatch]

lemma full_triangle {I : Type} [Finite I] (a b c : FullBand B t I) :
    rooted (a.sq c) ≤ rooted (a.sq b) + rooted (b.sq c) :=
  triangle _ (fun _ => dist_nonneg) (fun _ => dist_nonneg)
    (fun _ => dist_nonneg) (fun _ => dist_triangle ..)

open scoped Alphabet in
lemma band_triangle {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    (a b c : Obj B X) :
    rooted (a.sq c) ≤ rooted (a.sq b) + rooted (b.sq c) :=
  triangle _ (fun _ => dist_nonneg) (fun _ => dist_nonneg)
    (fun _ => dist_nonneg) (fun _ => dist_triangle ..)

end

lemma contract {I : Type} [Finite I] (a b : FullBand B t I) (J) :
    rooted ((a.onBand J).sq (b.onBand J)) ≤ rooted (a.sq b) :=
  rooted_mono ⟨_, rfl⟩ ⟨_, rfl⟩ (FullBand.onBand_sq_le ..)

lemma congr_full {I : Type} [Finite I] {a u b v : FullBand B t I}
    (h : rooted (a.sq u) ≤ 0) (g : rooted (b.sq v) ≤ 0) :
    rooted (a.sq b) ≤ rooted (u.sq v) := by
  rw [FullBand.sq_comm b] at g
  exact (full_triangle a u b).trans (add_le_of_nonpos_of_le h
    ((full_triangle u v b).trans (add_le_of_nonpos_right g)))

open scoped Alphabet in
omit [B.VanishingBatch] in
lemma congr_band {X : α → Type} [∀ i, AddCommGroup (X i)] [∀ i, Alphabet (X i)]
    {a u b v : Obj B X} (h : rooted (a.sq u) ≤ 0) (g : rooted (b.sq v) ≤ 0) :
    rooted (a.sq b) ≤ rooted (u.sq v) := by
  rw [Obj.sq_comm b] at g
  exact (band_triangle a u b).trans (add_le_of_nonpos_of_le h
    ((band_triangle u v b).trans (add_le_of_nonpos_right g)))

section bound

variable {a b c : ComplexBand B t Unit} {s : Bool}

lemma Ray.cross (ledger : FullBand.Ledger.{0}) (ray : Ray s a b)
    {f} (hf : Bounded B.U f) :
    (a.twins a).sq (curve s a b f) = a.sq b := by
  rw [← fixed ledger ray.source hf]
  unfold curve FullBand.graph
  rw [FullBand.sq_wire (uses_upper f), FullBand.sq_twins]
  cases s
  · change a.sq b + a.sq a = _
    rw [FullBand.sq_self, add_zero]
  · change a.sq a + a.sq b = _
    rw [FullBand.sq_self, zero_add]

lemma bad (ledger : FullBand.Ledger.{0}) (ba : Ray s a b) (ca : Ray s a c)
    {f g} (hf : Bounded B.U f) (hg : Bounded B.U g) :
    rooted ((curve s a b f).sq (curve s a c g)) ≤ rooted (a.sq b) + rooted (a.sq c) := by
  rw [← ba.cross ledger hf, ← ca.cross ledger hg, FullBand.sq_comm (a.twins a) (curve s a b f)]
  exact full_triangle _ _ _

lemma common (a b c : ComplexBand B t Unit) (s : Bool) (h) :
    (curve s a b h).sq (curve s a c h) = b.sq c := by
  unfold curve FullBand.graph
  rw [FullBand.sq_wire (uses_upper h), FullBand.sq_twins]
  cases s
  · change b.sq c + a.sq a = _
    rw [FullBand.sq_self, add_zero]
  · change a.sq a + b.sq c = _
    rw [FullBand.sq_self, zero_add]

lemma common_band (a b c : ComplexBand B t Unit) (s : Bool)
    {h} (safe : Safe K h) (J) :
    ((curve s a b h).onBand J).sq ((curve s a c h).onBand J) ≤
      (b.onBand (enlarged K J)).sq (c.onBand (enlarged K J)) := by
  have pr : ∀ᶠ i in B.U,
      Margin (realify ((upper (h i))⁻¹).transpose) (margin (K.height i)) :=
    (safe.and (K.grows.eventually (eventually_ge_atTop 2))).mono
      fun _ d => (prices.enlarged d.2 d.1).labels
  unfold curve FullBand.graph
  rw [FullBand.wire_eq_label, FullBand.wire_eq_label, FullBand.label_eq_act, FullBand.label_eq_act]
  refine (FullBand.smith_sq pr _ _ _).trans_eq ?_
  rw [FullBand.onBand_sq_twins]
  cases s
  · change (b.onBand (enlarged K J)).sq _ + (a.onBand _).sq (a.onBand _) = _
    rw [Obj.sq_self, add_zero]
    rfl
  · change (a.onBand (enlarged K J)).sq (a.onBand _) + _ = _
    rw [Obj.sq_self, zero_add]
    rfl

end bound

lemma Still.mist (still : Still K x y) {f g} (h : Haze K f g)
    {a b} (hx : x.Shows a) (hy : y.Shows b) :
    rooted ((a.graph b f).sq (a.graph b g)) ≤ 0 := by
  rw [← (hx.graph hy f).sq (hx.graph hy g), BandFamily.sq, rooted_sq _ (fun _ => dist_nonneg)]
  apply le_of_eq
  rw [trim_eq_zero_iff]
  simpa only [mul_zero] using (Batch.VanishingBatch.weight (B := B)).sqrt.mul (still h)

variable {s : Bool} {a b c : ComplexBand B t Unit}

def Unclear (s : Bool) (a b : ComplexBand B t Unit) (K : LogScale B.U) : Prop :=
  ∀ ⦃f g⦄, Haze K f g → rooted ((curve s a b f).sq (curve s a b g)) ≤ 0

lemma Still.unclear (hx : x.Shows a) (hy : y.Shows b)
    (st : Still K (cold s x y) (hot s x y)) : Unclear s a b K := by
  intro f g fg
  cases s
  · exact st.mist fg hy hx
  · exact st.mist fg hx hy

lemma survey (ledger : FullBand.Ledger.{0})
    (ba : Ray s a b) (ca : Ray s a c)
    (lb : Unclear s a b K) (lc : Unclear s a c K) :
    Survey s K a b c where
  first := ba.first ledger
  second := ca.second ledger
  center := ba.center ledger prices ca
  restricted := ba.restricted ledger prices ca
  fixed := fun h => fixed ledger ba.source h
  bad := bad ledger ba ca
  good {f g h} hb hc := by
    rw [← common a b c s h]
    refine le_antisymm (congr_full (lb hb) (lc hc)) (congr_full ?_ ?_)
    · rw [FullBand.sq_comm]; exact lb hb
    · rw [FullBand.sq_comm]; exact lc hc
  smith hb hc safe J :=
    (congr_band ((contract _ _ J).trans (lb hb)) ((contract _ _ J).trans (lc hc))).trans
      (rooted_mono ⟨_,rfl⟩ ⟨_,rfl⟩ (common_band a b c s safe J))

theorem findings (ledger : FullBand.Ledger.{0}) (ac : Across P B t r) (K : LogScale B.U) :
    Findings B t K where
  shows := BandFamily.Shows.graph
  pair := BandFamily.Shows.asPair
  edge _ _ := edge
  numerical hx hy hz tri s := by
    obtain ⟨l,h⟩ := trine_still ac hx hy hz tri s
    exact ⟨l, h, fun xy xz => survey ledger
      ⟨hx.obj_maxwell,hy.obj_maxwell,xy⟩ ⟨hx.obj_maxwell,hz.obj_maxwell,xz⟩
      (l.unclear hx.shows hy.shows) (h.unclear hx.shows hz.shows)⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.Grid.Coincidence
