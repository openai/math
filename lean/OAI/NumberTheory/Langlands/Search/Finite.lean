module

public import OAI.NumberTheory.Langlands.Search.Scan
public import OAI.NumberTheory.Langlands.Search.WindowFacts
public import OAI.NumberTheory.Langlands.Search.GaussLaw
import Mathlib.Data.Nat.Cast.Field

/-!
# Finite scan estimates

Existence of the scan law; nonasymptotic threshold comparison, concentration, and
upper and lower bounds.
-/

/-! Existence and comparison of scan-law realizations. -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
  {g n : ℕ}

/-- A realization of the scan in a centered Gaussian space. -/
def IsScan (X : Win g n → G.Var) : Prop :=
  ∀ i j, (X i).cov (X j) = overlap g n i j

variable {X : Win g n → G.Var}

lemma IsScan.self (h : IsScan X) (i) : (X i).cov (X i) = 1 :=
  (h i i).trans (overlap_self i)

lemma IsScan.isScanLaw (h : IsScan X) :
    IsScanLaw g n (μ.map (fun ω i => X i ω)) where
  joint := GSpace.joint_map X
  cov i j := (GSpace.cov_map X i j).trans (h i j)

lemma IsScanLaw.isScan {ν} (h : IsScanLaw g n ν) : IsScan h.joint.var :=
  fun i j => h.cov i j

lemma IsScanLaw.unique {ν ν'} (h : IsScanLaw g n ν) (h' : IsScanLaw g n ν') :
    ν = ν' := by
  have e : ν.map id = ν'.map id := GSpace.law_ext h.joint.var h'.joint.var
    fun i j => (h.isScan i j).trans (h'.isScan i j).symm
  rwa [Measure.map_id, Measure.map_id] at e

lemma isScan_of_band {M : ℕ} (hM : 0 < M) (hd : pitchDen g n ∣ M)
    (Y : Fin (2 * M) → G.Var)
    (hY : GSpace.Diagonal Y (fun _ => 1 / M)) :
    IsScan (fun i : Win g n => ∑ j ∈ band M i, Y j) := by
  intro i k
  rw [hY.cov_partials, Finset.sum_const, nsmul_eq_mul, band_overlap hd]
  have : (M : ℝ) ≠ 0 := (Nat.cast_pos.mpr hM).ne'
  field_simp

lemma scanLaw_spec (g n : ℕ) : IsScanLaw g n (scanLaw g n) := by
  apply Classical.epsilon_spec
  let M := pitchDen g n
  obtain ⟨μ, G, Y, hY⟩ := exists_white
    (fun _ : Fin (2 * M) => 1 / (M : ℝ)) (fun _ => by positivity)
  exact ⟨_, (isScan_of_band (pitchDen_pos g n) (dvd_refl _) Y hY).isScanLaw⟩

lemma IsScan.law (h : IsScan X) :
    μ.map (fun ω i => X i ω) = scanLaw g n :=
  h.isScanLaw.unique (scanLaw_spec g n)

lemma IsScan.prob (h : IsScan X) (z : ℝ) :
    μ.real {ω | ∃ i, target g n z ≤ X i ω} = pScan g n z := by
  rw [pScan, ← h.law]
  have hm : MeasurableSet {x : Win g n → ℝ | ∃ i, target g n z ≤ x i} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  exact (prob_map _ (measurable_pi_iff.mpr fun i => (X i).measurable) hm).symm

lemma IsScan.bin_eq (h : IsScan X) (a b : Bin n) (t : ℝ) :
    μ.real {ω | ∃ i, t ≤ X (a, i) ω} = μ.real {ω | ∃ i, t ≤ X (b, i) ω} := by
  have hm : MeasurableSet {x : Tick g n → ℝ | ∃ i, t ≤ x i} := by
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  exact GSpace.prob_eq (fun i => X (a, i)) (fun i => X (b, i))
    (fun i j => by rw [h, h]; simp [overlap, offset]) hm

lemma IsScan.le_bins (h : IsScan X) (a : Bin n) (z : ℝ) :
    pScan g n z ≤ Fintype.card (Bin n) * μ.real {ω | ∃ i, target g n z ≤ X (a, i) ω} := by
  have := G.prob
  calc
    _ = μ.real (⋃ b, {ω | ∃ i, target g n z ≤ X (b, i) ω}) := by
      rw [← h.prob]
      congr 1
      ext
      simp
    _ ≤ ∑ b, μ.real {ω | ∃ i, target g n z ≤ X (b, i) ω} :=
      measureReal_iUnion_fintype_le _
    _ = _ := by
      rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
      exact Finset.sum_congr rfl fun b _ => h.bin_eq b _ _

end OAI.NumberTheory.Langlands.Search

end
end

/-!
## Offset-threshold comparison

The likelihoods of two exceedance thresholds are compared by tilting a common
coordinate (covariance one with every scan variable). On the exceedance event this
coordinate concentrates near T. No independence approximation between bins is needed.
-/

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory
open GSpace.Var

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
  {g n : ℕ} {X : Win g n → G.Var}

/-- Tail with an auxiliary test; centering uses covariance with the spike variable. -/
public lemma spike_joint (A Y : G.Var) (hA : A.cov A = 1)
    (z d a : ℝ) (ha : 0 ≤ a) :
    μ.real {ω | target g n z ≤ A ω ∧ d ≤ Y ω - T g n * A.cov Y} ≤
      tailBase g n * Real.exp (-z + a ^ 2 * Y.cov Y / 2 - a * d) := by
  let t : ℝ := T g n
  have ht : 0 < t := T_pos' ..
  have e : t * target g n z = t ^ 2 + z := by
    change t * (t + z / t) = _
    rw [mul_add, sq, mul_div_cancel₀ _ ht.ne']
  refine ((t • A + a • Y).prob_le _ (t ^ 2 + z + a * (d + t * A.cov Y)) ?_).trans ?_
  · intro ω h
    rw [← e]
    exact add_le_add (mul_le_mul_of_nonneg_left h.1 ht.le)
      (mul_le_mul_of_nonneg_left (le_sub_iff_add_le.mp h.2) ha)
  · apply le_of_eq
    rw [tailBase, ← Real.exp_add]
    apply congrArg Real.exp
    simp only [cov_add_left, cov_add_right, cov_smul_left, cov_smul_right, cov_comm Y A, hA]
    dsimp only [t]
    ring

public lemma IsScan.common (h : IsScan X) [Nonempty (Win g n)] :
    ∃ C : G.Var, (∀ i, C.cov (X i) = 1) ∧ C.cov C ≤ 2 := by
  obtain ⟨p, hp⟩ := Finite.exists_min (offset g n)
  obtain ⟨q, hq⟩ := Finite.exists_max (offset g n)
  let d := 1 + overlap g n p q
  have hd : 1 ≤ d := le_add_of_nonneg_right (overlap_pos p q).le
  let C := d⁻¹ • (X p + X q)
  have e (i) : C.cov (X i) = 1 := by
    have o : overlap g n p i + overlap g n q i = d := by
      unfold d overlap
      rw [abs_of_nonpos (sub_nonpos.mpr (hp i)), abs_of_nonneg (sub_nonneg.mpr (hq i)),
        abs_of_nonpos (sub_nonpos.mpr (hp q))]
      ring
    unfold C
    rw [cov_smul_left, cov_add_left, h, h, o]
    exact inv_mul_cancel₀ (zero_lt_one.trans_le hd).ne'
  refine ⟨C, e, ?_⟩
  change C.cov (d⁻¹ • (X p + X q)) ≤ 2
  rw [cov_smul_right, cov_add_right, e, e, one_add_one_eq_two]
  exact mul_le_of_le_one_left (by norm_num) (inv_le_one_of_one_le₀ hd)

public lemma tailBase_pos (g n : ℕ) : 0 < tailBase g n := Real.exp_pos _

/-- Exceptional mass bound for the common coordinate deviation beyond `d`. -/
@[expose] public noncomputable def scanErr (g n : ℕ) (z d : ℝ) : ℝ :=
  Fintype.card (Win g n) * (2 * (tailBase g n * Real.exp (-z - d ^ 2 / 4)))

private lemma spike_abs (A Y : G.Var) (hA : A.cov A = 1) (hY : Y.cov Y ≤ 2)
    (z d : ℝ) (hd : 0 ≤ d) :
    μ.real {ω | target g n z ≤ A ω ∧ d ≤ |Y ω - T g n * A.cov Y|} ≤
      2 * (tailBase g n * Real.exp (-z - d ^ 2 / 4)) := by
  have := G.prob
  let s (Z : G.Var) := {ω | target g n z ≤ A ω ∧ d ≤ Z ω - T g n * A.cov Z}
  have bound (Z : G.Var) (hZ : Z.cov Z ≤ 2) :
      μ.real (s Z) ≤ tailBase g n * Real.exp (-z - d ^ 2 / 4) := by
    refine (spike_joint A Z hA z d (d / 2) (by positivity)).trans
      (mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr ?_) (tailBase_pos ..).le)
    linarith only [mul_le_mul_of_nonneg_left hZ (sq_nonneg d)]
  rw [two_mul]
  refine (measureReal_mono ?_).trans ((measureReal_union_le (s Y) (s (-Y))).trans
    (add_le_add (bound Y hY) (bound (-Y) (by simpa))))
  rintro ω ⟨ha, h⟩
  rcases le_max_iff.mp h with r | r
  · exact Or.inl ⟨ha, r⟩
  · refine Or.inr ⟨ha, ?_⟩
    rw [cov_neg_right, GSpace.Var.neg_apply, mul_neg]
    linarith

public lemma IsScan.cov_concentration (h : IsScan X)
    (Y : G.Var) (hY : Y.cov Y ≤ 2) (z d : ℝ) (hd : 0 ≤ d) :
    μ.real {ω | ∃ i, target g n z ≤ X i ω ∧ d ≤ |Y ω - T g n * (X i).cov Y|} ≤
      scanErr g n z d := by
  have := G.prob
  rw [Set.ofPred_exists, scanErr, ← nsmul_eq_mul, ← Finset.card_univ,
    ← Finset.sum_const]
  exact (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun i _ =>
    spike_abs (X i) Y (h.self i) hY z d hd)

public lemma IsScan.concentration (h : IsScan X)
    (C : G.Var) (e : ∀ i, C.cov (X i) = 1) (hC : C.cov C ≤ 2)
    (z d : ℝ) (hd : 0 ≤ d) :
    μ.real {ω | (∃ i, target g n z ≤ X i ω) ∧ d ≤ |C ω - T g n|} ≤ scanErr g n z d := by
  have e' (i) : (X i).cov C = 1 := (cov_comm ..).trans (e i)
  simpa only [e', mul_one, exists_and_right] using h.cov_concentration C hC z d hd

private lemma compare_aux (h : IsScan X) [Nonempty (Win g n)]
    (z z' d : ℝ) (hd : 0 ≤ d) :
    (pScan g n z - scanErr g n z d) *
      Real.exp ((z - z') - |(z - z') / T g n| * d - ((z - z') / T g n) ^ 2)
      ≤ pScan g n z' := by
  have := G.prob
  obtain ⟨C, e, hC⟩ := h.common
  let E (u : ℝ) : Set (Win g n → ℝ) := {x | ∃ i, target g n u ≤ x i}
  have mE : MeasurableSet (E z) := by
    unfold E
    rw [Set.ofPred_exists]
    exact .iUnion fun i => measurableSet_le measurable_const (measurable_pi_apply i)
  let S := (fun ω i => X i ω) ⁻¹' E z
  let S₀ := S ∩ {ω | |C ω - T g n| < d}
  have mS : MeasurableSet S := mE.preimage (by fun_prop)
  have mS₀ : MeasurableSet S₀ := mS.inter (measurableSet_lt (by fun_prop) measurable_const)
  have mass : pScan g n z - scanErr g n z d ≤ μ.real S₀ := by
    rw [← h.prob]
    change μ.real S - _ ≤ _
    have sub : S₀ ⊆ S := Set.inter_subset_left
    rw [sub_le_comm, ← measureReal_sdiff sub mS₀]
    refine le_trans (measureReal_mono ?_) (h.concentration C e hC z d hd)
    rintro ω ⟨hω, hn⟩
    exact ⟨hω, le_of_not_gt (fun hl => hn ⟨hω, hl⟩)⟩
  let a : ℝ := (z - z') / T g n
  let Z := a • C
  calc
    _ ≤ μ.real S₀ * Real.exp ((z - z') - |a| * d - a ^ 2) :=
      mul_le_mul_of_nonneg_right mass (Real.exp_pos _).le
    _ ≤ (μ.tilted Z).real S₀ := by
      apply Z.le_tilted mS₀
      refine .of_forall fun ω hω => ?_
      unfold Z
      rw [GSpace.Var.smul_apply, cov_smul_self]
      apply sub_le_sub
      · have hz : a * T g n = z - z' := div_mul_cancel₀ _ (T_pos' ..).ne'
        rw [← hz, sub_le_comm, ← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul, abs_sub_comm]
        exact mul_le_mul_of_nonneg_left (le_of_lt hω.2) (abs_nonneg _)
      · exact (div_le_iff₀ (by norm_num : (0:ℝ) < 2)).mpr
          (mul_le_mul_of_nonneg_left hC (sq_nonneg _))
    _ ≤ (μ.tilted Z).real S := measureReal_mono Set.inter_subset_left
    _ = _ := by
      rw [← h.prob]
      refine (Z.tilted_event X mE).trans ?_
      congr 1
      ext ω
      exact exists_congr fun i => by
        dsimp only [Z]
        rw [cov_smul_left, e, mul_one, ← sub_le_iff_le_add]
        rw [show target g n z - a = target g n z' by unfold target a; ring]

public lemma compare_pScan [Nonempty (Win g n)] (z z' d : ℝ) (hd : 0 ≤ d) :
    (pScan g n z - scanErr g n z d) *
      Real.exp ((z - z') - |(z - z') / T g n| * d - ((z - z') / T g n) ^ 2)
      ≤ pScan g n z' :=
  compare_aux (scanLaw_spec g n).isScan z z' d hd

end OAI.NumberTheory.Langlands.Search

/-! Polylog-sharp scan bounds. The lower bound subsamples one bin. -/

noncomputable section

namespace OAI.NumberTheory.Langlands.Search
open MeasureTheory Set ProbabilityTheory

private lemma thin {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] [Fintype ι]
    (s : ι → Set Ω) (hs : ∀ i, MeasurableSet (s i))
    {a b : ℝ} (ha : ∀ i, a ≤ μ.real (s i))
    (hb : ∀ i j, i ≠ j → μ.real (s i ∩ s j) ≤ b)
    (hb0 : 0 ≤ b) :
    Fintype.card ι * (a - Fintype.card ι * b) ≤ μ.real (⋃ i, s i) := by
  classical
  let bad (i j) := if i = j then ∅ else s i ∩ s j
  let u (i) := s i \ ⋃ j, bad i j
  have hu (i) : MeasurableSet (u i) := by
    apply (hs i).diff
    apply MeasurableSet.iUnion
    intro j
    unfold bad
    split
    · exact .empty
    · exact (hs i).inter (hs j)
  have disj : Pairwise (fun i j => Disjoint (u i) (u j)) := by
    intro i j h
    exact disjoint_left.mpr fun _ hi hj =>
      hi.2 (mem_iUnion.mpr ⟨j, by rw [show bad i j = _ from ite_eq_right h]; exact ⟨hi.1, hj.1⟩⟩)
  have sub : (⋃ i, u i) ⊆ ⋃ i, s i := iUnion_mono fun _ => sdiff_subset
  refine le_trans ?_ (measureReal_mono sub)
  rw [measureReal_iUnion_fintype disj hu]
  have bnd (i) : μ.real (⋃ j, bad i j) ≤ Fintype.card ι * b := by
    rw [← nsmul_eq_mul, ← Finset.card_univ, ← Finset.sum_const]
    refine (measureReal_iUnion_fintype_le _).trans (Finset.sum_le_sum fun j _ => ?_)
    unfold bad
    split
    · rwa [measureReal_empty]
    · exact hb _ _ ‹_›
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    (show (∑ _i : ι, (a - Fintype.card ι * b)) ≤ ∑ i, μ.real (u i) from
      Finset.sum_le_sum fun i _ =>
        (sub_le_sub (ha i) (bnd i)).trans (le_measureReal_sdiff (measure_ne_top _ _)))

variable {g n : ℕ}

private def countThin (g n : ℕ) := T g n ^ 2 / B n ^ 4

private lemma countThin_cast (g n : ℕ) :
    (countThin g n : ℝ) = (T g n : ℝ) ^ 2 / (B n : ℝ) ^ 4 := by
  rw [countThin, Nat.cast_div
    ((B_pow_dvd_T g n (by decide)).trans (dvd_pow_self _ (by decide))) (by
      rw [Nat.cast_pow]; exact pow_ne_zero _ (B_pos' _).ne')]
  push_cast
  rfl

private def sample (hn : 2 < B n) (i : Fin (countThin g n)) : Win g n :=
  (⟨0, Nat.sub_pos_of_lt hn⟩, ⟨i.val * B n ^ 10, by
    calc
      _ < countThin g n * B n ^ 10 := Nat.mul_lt_mul_of_pos_right i.isLt
        (pow_pos (B_pos _) _)
      _ = B n ^ 6 * (countThin g n * B n ^ 4) := by ring
      _ ≤ ((B n - 1) * B n ^ 6) * T g n ^ 2 :=
        Nat.mul_le_mul (le_mul_of_one_le_left' (by omega)) (Nat.div_mul_le_self ..)
  ⟩)

private lemma sample_gap (hn : 2 < B n) (i j : Fin (countThin g n)) (h : i ≠ j) :
    (B n : ℝ) ^ 2 ≤
      |offset g n (sample hn i) - offset g n (sample hn j)| * (T g n : ℝ) ^ 2 := by
  wlog e : j < i generalizing i j
  · rw [abs_sub_comm]
    exact this j i (Ne.symm h) (lt_of_le_of_ne (le_of_not_gt e) h)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_abs_self _) (sq_nonneg _))
  simp only [offset, sample, add_sub_add_left_eq_sub, Nat.cast_mul, Nat.cast_pow, pitch]
  rw [← sub_mul, ← sub_mul]
  have := B_pos' n
  have := T_pos' g n
  field_simp
  have h' : (j.val : ℝ) + 1 ≤ i.val := by exact_mod_cast (show j.val + 1 ≤ i.val from e)
  linarith

private def c := (Real.sqrt (2 * Real.pi))⁻¹
private def p (g n : ℕ) := (gaussianReal 0 1).real (Ici (T g n : ℝ))

private lemma pdf (g n : ℕ) :
    gaussianPDFReal 0 1 (T g n) = c * tailBase g n := by
  simp [gaussianPDFReal_def, tailBase, c]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {G : GSpace μ}
    {X : Win g n → G.Var}

private lemma single (h : IsScan X) (i) :
    μ.real {ω | target g n 0 ≤ X i ω} = p g n := by
  rw [target, zero_div, add_zero]
  change μ.real ((X i) ⁻¹' Ici _) = _
  rw [measureReal_def, ← Measure.map_apply (X i).measurable measurableSet_Ici,
    (X i).law, h.self, Real.toNNReal_one]
  rfl

private lemma upper (h : IsScan X) :
    pScan g n 0 ≤ tailBase g n * T g n * (B n : ℝ) ^ 8 * c := by
  have := G.prob
  rw [← h.prob, Set.ofPred_exists]
  calc
    _ ≤ ∑ i, μ.real {ω | target g n 0 ≤ X i ω} := measureReal_iUnion_fintype_le _
    _ = Fintype.card (Win g n) * p g n := by
      simp only [single h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    _ ≤ ((B n : ℝ) ^ 8 * (T g n : ℝ) ^ 2) * (c * tailBase g n / T g n) := by
      rw [← pdf]
      exact mul_le_mul (by exact_mod_cast win_card_le g n) (mills_upper (T_pos' ..))
        measureReal_nonneg (by positivity)
    _ = _ := by
      have := T_pos' g n
      field_simp

private lemma double (h : IsScan X) (hn : 2 < B n) (i j) (e : i ≠ j) :
    μ.real ({ω | target g n 0 ≤ X (sample hn i) ω} ∩ {ω | target g n 0 ≤ X (sample hn j) ω}) ≤
      tailBase g n * Real.exp (-((B n : ℝ) ^ 2) / 4) := by
  rw [target, zero_div, add_zero]
  refine ((X (sample hn i) + X (sample hn j)).prob_le_scaled _
    ((T g n : ℝ) + T g n) (fun _ h => add_le_add h.1 h.2)
    (T g n / 2) (by positivity)).trans ?_
  rw [tailBase, ← Real.exp_add]
  apply Real.exp_le_exp.mpr
  simp only [GSpace.Var.cov_add_left, GSpace.Var.cov_add_right]
  rw [GSpace.Var.cov_comm (X (sample hn j)) (X (sample hn i)), h.self, h.self, h, overlap]
  linarith only [sample_gap hn i j e]

private lemma lower (h : IsScan X) (hn : 2 < B n) :
    tailBase g n * T g n / (B n : ℝ) ^ 4 *
      ((1 - 1 / (T g n : ℝ) ^ 2) * c -
        ((T g n : ℝ) ^ 3 / (B n : ℝ) ^ 4) * Real.exp (-((B n : ℝ) ^ 2) / 4)) ≤
      pScan g n 0 := by
  have := G.prob
  rw [← h.prob]
  let s (i) := {ω | target g n 0 ≤ X (sample hn i) ω}
  have sub : (⋃ i, s i) ⊆ {ω | ∃ i, target g n 0 ≤ X i ω} :=
    iUnion_subset fun i _ h => ⟨_, h⟩
  have ms (i) : MeasurableSet (s i) := measurableSet_le measurable_const (X _).measurable
  have b (i) := (mills_lower (T_pos' g n)).trans_eq (single h (sample hn i)).symm
  have q := (thin s ms b (double h hn)
    (mul_nonneg (tailBase_pos ..).le (Real.exp_pos _).le)).trans (measureReal_mono sub)
  rw [pdf, Fintype.card_fin, countThin_cast] at q
  apply le_trans _ q
  apply le_of_eq
  have := T_pos' g n
  have := B_pos' n
  field_simp

public lemma pScan_upper (g n : ℕ) :
    pScan g n 0 ≤ tailBase g n * T g n * (B n : ℝ) ^ 8 * (Real.sqrt (2 * Real.pi))⁻¹ :=
  upper (scanLaw_spec g n).isScan

public lemma pScan_lower (g : ℕ) (hn : 2 < B n) :
    tailBase g n * T g n / (B n : ℝ) ^ 4 *
      ((1 - 1 / (T g n : ℝ) ^ 2) * (Real.sqrt (2 * Real.pi))⁻¹ -
        ((T g n : ℝ) ^ 3 / (B n : ℝ) ^ 4) * Real.exp (-((B n : ℝ) ^ 2) / 4)) ≤
      pScan g n 0 :=
  lower (scanLaw_spec g n).isScan hn

end OAI.NumberTheory.Langlands.Search
