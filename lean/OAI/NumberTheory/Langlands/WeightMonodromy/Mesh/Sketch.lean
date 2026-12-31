module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Mesh
public import OAI.NumberTheory.Langlands.PhaseFold

/-!
# Sketching thick profiles

A sketch of scale N has floor multiplicities. Allow a computation to work
with either such integer counts, or weighted profiles using the multiset
pairing. Rounding is controlled uniformly in **relative** error.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Mesh

open MeasureTheory Filter Topology

variable {G : Type} {p : ℕ}

section
variable (p) [Fact p.Prime]

lemma one_lt : 1 < (p:ℝ) := by
  exact_mod_cast (Fact.out : p.Prime).one_lt

lemma pos : 0 < (p:ℝ) := zero_lt_one.trans (one_lt p)

lemma L_pos : 0 < L p := Real.log_pos (one_lt p)

lemma exp_L : Real.exp (L p) = (p:ℝ) := Real.exp_log (pos p)

lemma exp_rise (s : ℝ) (i : ℤ) :
    Real.exp (rise p s i) = Real.exp s * (p:ℝ)^i := by
  rw [rise, Real.exp_add, L, ← Real.log_zpow, Real.exp_log (zpow_pos (pos p) _)]

lemma vol_shell : volume.real (shell p) = L p := by
  simp [shell, (L_pos p).le]

end

lemma ms_shell (p) : MeasurableSet (shell p) := measurableSet_Ico

lemma finite_shell (p) : volume (shell p) ≠ ⊤ := measure_Ico_lt_top.ne

lemma rise_add (p) (s : ℝ) (i j : ℤ) : rise p s (i+j) = rise p (rise p s i) j := by
  simp [rise, add_mul, add_assoc]

/-- Strip index of a slope. -/
def level (p) (s : ℝ) := ⌊s / L p⌋

section
variable [Fact p.Prime] {s : ℝ} {i : ℤ}

lemma level_eq : level p s = i ↔ rise p s (-i) ∈ shell p := by
  rw [level, Int.floor_eq_iff, le_div_iff₀ (L_pos p), div_lt_iff₀ (L_pos p),
    rise, Int.cast_neg, shell, Set.mem_Ico]
  constructor <;> rintro ⟨h,g⟩ <;> constructor <;> linarith

lemma level_rise (i : ℤ) : level p (rise p s i) = i ↔ s ∈ shell p := by
  rw [level_eq, ← rise_add]
  simp [rise]

lemma exists_rise (p) [Fact p.Prime] (t : ℝ) :
    ∃ s ∈ shell p, ∃ i, rise p s i = t :=
  ⟨_, (level_eq (s:=t)).mp rfl, _, by rw [← rise_add, neg_add_cancel]; simp [rise]⟩

lemma rise_unique {t a : ℝ} {i j : ℤ} (hi : rise p t i ∈ Set.Ico a (a+L p))
    (hj : rise p t j ∈ Set.Ico a (a+L p)) : i = j := by
  have aux (k : ℤ) (hk : rise p t k ∈ Set.Ico a (a+L p)) : level p (t-a) = -k := by
    rw [level_eq, neg_neg]
    rw [rise, Set.mem_Ico] at hk
    rw [shell, rise, Set.mem_Ico]
    constructor <;> linarith
  exact neg_inj.mp ((aux i hi).symm.trans (aux j hj))

end

/-- The weight at a tag, at folded slope s. -/
def weight (p : ℕ) (x : StepProfile G) (s : ℝ) (a : Tag G) : ℝ :=
  x (rise p s a.1) a.2

lemma weight_nonneg (p) (x : StepProfile G) (s a) : 0 ≤ weight p x s a := x.nonneg ..

section

private lemma csum {α β : Type} [AddCommMonoid β] (S : Finset α) (f : α → ℝ → β)
    (hf : ∀ i, CompactStep 0 (f i)) :
    CompactStep 0 (fun s => ∑ i ∈ S, f i s) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp; exact .const _
  | insert i S hi ih =>
    simp only [Finset.sum_insert hi]
    exact (hf i).map₂ ih (·+·) (zero_add _)

/-- Finite set of possible tags. -/
def universeOf (p : ℕ) (J : Band G) [Finite G] : Finset (Tag G) :=
  (Finset.Icc (level p J.left) (level p J.right)) ×ˢ Set.univ.toFinite.toFinset

variable [Finite G] [Fact p.Prime] {s : ℝ}

lemma level_mono (p : ℕ) [Fact p.Prime] : Monotone (level p) :=
  fun _ _ h => Int.floor_mono (div_le_div_of_nonneg_right h (L_pos p).le)

lemma mem_universeOf (hs : s ∈ shell p) {J : Band G} {a : Tag G}
    (h : (rise p s a.1, a.2) ∈ J) : a ∈ universeOf p J := by
  obtain ⟨hl,hr⟩ := J.le_hull h
  have e := (level_rise a.1).mpr hs
  refine Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨?_,?_⟩, by simp⟩
  · exact (level_mono p hl).trans e.le
  · exact e.ge.trans (level_mono p hr.le)

lemma support_weight (x : StepProfile G) (hs : s ∈ shell p) {a : Tag G}
    (ha : weight p x s a ≠ 0) :
    a ∈ universeOf p x.support := mem_universeOf hs ha

lemma finite_support_weight (x : StepProfile G) (hs : s ∈ shell p) :
    (Function.support (weight p x s)).Finite :=
  (Finset.finite_toSet _).subset (fun _ => support_weight x hs)

open Classical in
private lemma sketch_spec (p) [Fact p.Prime] (x : StepProfile G) (N) :
    ∀ s ∈ shell p, ∀ a, (sketch p x N s).count a = ⌊weight p x s a * N⌋₊ := by
  unfold sketch
  refine Classical.epsilon_spec (p := fun f : SimpleFunc ℝ (Tags G) =>
    ∀ s ∈ shell p, ∀ a, (f s).count a = ⌊weight p x s a * N⌋₊) ?_
  let S := universeOf p x.support
  let f (a : Tag G) (s : ℝ) := Multiset.replicate ⌊weight p x s a * N⌋₊ a
  have hf (a : Tag G) : CompactStep 0 (f a) := by
    simpa only [sub_neg_eq_add, f, weight, rise] using
      (x.compactStep.shift (-(a.1 * L p))).map
        (fun v => Multiset.replicate ⌊v a.2 * N⌋₊ a) (by simp)
  let : MeasurableSpace (Tags G) := ⊤
  have d := csum S f hf
  refine ⟨⟨_, fun _ => d.measurable (by trivial), d.finite_range⟩, ?_⟩
  intro s hs a
  change (∑ b ∈ S, f b s).count a = ⌊weight p x s a * N⌋₊
  have he : (∑ b ∈ S, f b s).count a = ∑ b ∈ S, (f b s).count a := Multiset.count_sum
  rw [he]
  rw [Finset.sum_eq_single a]
  · simp [f]
  · intro b hb hn; simp [f, Multiset.count_replicate, hn]
  · intro ha
    have e : weight p x s a = 0 := not_ne_iff.mp (fun h => ha (support_weight x hs h))
    simp [f, e]

lemma count_sketch [DecidableEq (Tag G)] (x : StepProfile G) (N)
    (hs : s ∈ shell p) (a : Tag G) :
    (sketch p x N s).count a = ⌊weight p x s a * N⌋₊ := by
  rw [← sketch_spec p x N s hs a]
  congr 1

lemma weight_ne (x : StepProfile G) {N} (hs : s ∈ shell p) {a}
    (ha : a ∈ sketch p x N s) : weight p x s a ≠ 0 := by
  classical
  intro h
  rw [← Multiset.count_pos, count_sketch x N hs, h] at ha
  simp at ha

lemma sketch_mono {x y : StepProfile G} {M N} (h : x ≤ y) (h' : M ≤ N) (hN : 0 ≤ N)
    (hs : s ∈ shell p) : sketch p x M s ≤ sketch p y N s := by
  classical
  rw [Multiset.le_iff_count]
  intro a
  rw [count_sketch _ M hs, count_sketch _ N hs]
  exact Nat.floor_mono
    ((mul_le_mul_of_nonneg_left h' (weight_nonneg ..)).trans
      (mul_le_mul_of_nonneg_right (h ..) hN))

open Classical in
lemma count_stamp [DecidableEq (Tag G)] (J : Band G) (n) (hs : s ∈ shell p) (a : Tag G) :
    (stamp p J n s).count a = if (rise p s a.1,a.2) ∈ J then n else 0 := by
  rw [stamp, count_sketch _ _ hs, weight, Band.profile_apply]
  split <;> simp

lemma stamp_mono {I J : Band G} {m n : ℕ} (h : I ≤ J) (h' : m ≤ n)
    (hs : s ∈ shell p) : stamp p I m s ≤ stamp p J n s :=
  sketch_mono (Band.profile_mono h (by exact_mod_cast h')) le_rfl zero_le_one hs

lemma mem_stamp (J : Band G) (n) (hs : s ∈ shell p) (a : Tag G) :
    a ∈ stamp p J n s ↔ (rise p s a.1,a.2) ∈ J ∧ 0 < n := by
  classical
  rw [← Multiset.count_pos, count_stamp _ _ hs]
  split <;> simp_all

lemma sketch_profile (J : Band G) (w : ℝ) {N} (hN : 0 ≤ N) (hs : s ∈ shell p) :
    sketch p (J.profile w) N s = stamp p J ⌊w*N⌋₊ s := by
  classical
  ext a
  rw [count_stamp _ _ hs, count_sketch _ _ hs, weight, Band.profile_apply]
  split
  · rcases le_total 0 w with h | h
    · rw [max_eq_left h]
    · rw [max_eq_right h, zero_mul, Nat.floor_zero,
        Nat.floor_of_nonpos (mul_nonpos_of_nonpos_of_nonneg h hN)]
  · simp

end

/-- Profile actually realized at scale N. -/
def snapped (x : StepProfile G) (N : ℝ) : StepProfile G where
  toFun s g := ⌊x s g * N⌋₊
  compactStep' := x.compactStep.map (fun v g => (⌊v g * N⌋₊:ℝ)) (by simp)
  nonneg' _ _ := by positivity

lemma snapped_apply (x : StepProfile G) (N s g) :
    snapped x N s g = ⌊x s g * N⌋₊ := rfl

lemma snapped_le (x : StepProfile G) {N} (hN : 0 ≤ N) : snapped x N ≤ x.scale N := by
  intro s g
  dsimp only
  rw [snapped_apply, StepProfile.scale_apply_of_nonneg _ _ _ hN, mul_comm N]
  exact Nat.floor_le (mul_nonneg (x.nonneg ..) hN)

lemma scale_le_snapped [Finite G] (x : StepProfile G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N, x.scale (N-C) ≤ snapped x N := by
  obtain ⟨c,hc⟩ := (x.finite_range.image (·⁻¹)).bddAbove
  let C := max c 0
  refine ⟨C, le_max_right .., ?_⟩
  intro N s g
  dsimp only
  rw [StepProfile.scale_apply, snapped_apply]
  rcases le_total 0 (N-C) with h | h
  · rw [max_eq_left h]
    rcases (x.nonneg s g).eq_or_lt with e | hp
    · simp [← e]
    · have hC : 1 ≤ C * x s g := by
        rw [← div_le_iff₀ hp, one_div]
        exact le_trans (hc ⟨_,⟨(s,g),rfl⟩,rfl⟩) (le_max_left ..)
      linarith [Nat.lt_floor_add_one (x s g * N)]
  · simp [max_eq_right h]

lemma tendsto_mass_snapped [Finite G] (x : StepProfile G) :
    Tendsto (fun N => (snapped x N).mass / N) atTop (𝓝 x.mass) := by
  obtain ⟨C,hC,h⟩ := scale_le_snapped x
  have hlim : Tendsto (fun N => (1-C/N)*x.mass) atTop (𝓝 x.mass) := by
    simpa using (((tendsto_const_nhds (x := (1:ℝ))).sub
      (tendsto_const_nhds.div_atTop (a := C) tendsto_id)).mul_const x.mass)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds ?_ ?_
  · filter_upwards [eventually_gt_atTop C] with N hN
    rw [le_div_iff₀ (hC.trans_lt hN)]
    apply le_trans _ (StepProfile.mass_mono (h N))
    rw [StepProfile.mass_scale, max_eq_left (sub_nonneg.mpr hN.le)]
    have hp := hC.trans_lt hN
    apply le_of_eq
    field_simp
  · filter_upwards [eventually_gt_atTop 0] with N hN
    rw [div_le_iff₀ hN]
    refine (StepProfile.mass_mono (snapped_le x hN.le)).trans ?_
    rw [StepProfile.mass_scale, max_eq_left hN.le, mul_comm]

/-- Pairing with multiplicities. -/
def pair {α : Type} (w : Multiset α) (u : α → ℝ) := (w.map u).sum

section

variable {α : Type} (w : Multiset α) (u : α → ℝ)

lemma pair_const (c : ℝ) : pair w (fun _ => c) = w.card * c := by
  induction w using Multiset.induction_on with
  | empty => simp [pair]
  | cons a w ih =>
    simp only [pair, Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons] at *
    rw [ih, Nat.cast_add, Nat.cast_one]
    ring

lemma pair_piece (P : α → Prop) [DecidablePred P] :
    pair w (fun a => if P a then 1 else 0) = (w.filter P).card := by
  induction w using Multiset.induction_on with
  | empty => simp [pair]
  | cons a w ih =>
    simp only [pair, Multiset.map_cons, Multiset.sum_cons, Multiset.filter_cons] at *
    rw [ih]
    split <;> simp [add_comm]

lemma pair_hasSum [DecidableEq α] :
    HasSum (fun a => w.count a * u a) (pair w u) := by
  induction w using Multiset.induction_on with
  | empty => simp [pair]
  | cons a w ih =>
    have he : (fun b => (a ::ₘ w).count b * u b) =
        fun b => (if b = a then u a else 0) + w.count b * u b := by
      ext b
      rw [Multiset.count_cons]
      by_cases h : a = b
      · subst b; simp; ring
      · simp [Ne.symm h]
    rw [he, pair, Multiset.map_cons, Multiset.sum_cons]
    exact (hasSum_ite_eq a (u a) _).add ih
end

variable [Finite G] [Fact p.Prime] {s : ℝ}

lemma summable_weight_mul (x : StepProfile G) (hs : s ∈ shell p) (u : Tag G → ℝ) :
    Summable (fun a => weight p x s a * u a) :=
  summable_of_hasFiniteSupport ((finite_support_weight x hs).subset
    (fun _ h e => h (by simp only [e, zero_mul])))

lemma count_eq_weight [DecidableEq (Tag G)] (x : StepProfile G) (N)
    (hs : s ∈ shell p) (a) :
    ((sketch p x N s).count a : ℝ) = weight p (snapped x N) s a := by
  rw [count_sketch _ _ hs]
  rfl

lemma pair_sketch (x : StepProfile G) (N) (hs : s ∈ shell p) (u) :
    pair (sketch p x N s) u = ∑' a, weight p (snapped x N) s a * u a := by
  classical
  rw [← (pair_hasSum _ _).tsum_eq]
  simp only [count_eq_weight _ _ hs]

lemma card_sketch (x : StepProfile G) (N) (hs : s ∈ shell p) :
    ((sketch p x N s).card : ℝ) =
      ((snapped x N).lump (fun _ => ())).fold (L p) 1 s () := by
  rw [← mul_one ((sketch p x N s).card:ℝ), ← pair_const, pair_sketch _ _ hs,
    (summable_weight_mul _ hs _).tsum_prod]
  simp [weight, rise, StepProfile.fold, StepProfile.lump_apply]

lemma area_sketch (p : ℕ) [Fact p.Prime] (x : StepProfile G) (N) :
    (∫ s in shell p, ((sketch p x N s).card:ℝ)) = (snapped x N).mass := by
  trans ∫ s in shell p, ((snapped x N).lump (fun _ => ())).fold (L p) 1 s ()
  · exact setIntegral_congr_fun (ms_shell p) (fun _ hs => card_sketch x N hs)
  simpa [shell] using
    ((snapped x N).lump (fun _ => ())).mass_fold (L_pos p) 1 0

lemma area_stamp (p : ℕ) [Fact p.Prime] (J : Band G) (n) :
    (∫ s in shell p, ((stamp p J n s).card:ℝ)) = n * J.mass := by
  rw [stamp, area_sketch]
  have e : snapped (J.profile n) 1 = J.profile n := by
    ext
    rw [snapped_apply, Band.profile_apply]
    split <;> simp
  rw [e]
  simp

section

variable (P : PhaseData G)

/-- Row after folding. -/
def row (a : Tag G) : P.Row := (P.step ^ (-a.1)) (P.row a.2)

open Classical in
/-- Tag subword on a row. -/
def lane (w : Tags G) (r : P.Row) := w.filter (row P · = r)

section
omit [Finite G]
lemma lane_def (w) (r) [DecidablePred (row P · = r)] :
    lane P w r = w.filter (row P · = r) := by
  rw [lane]; congr

lemma row_eq (a : Tag G) (r) :
    row P a = r ↔ P.row a.2 = (P.step ^ a.1) r := by
  rw [row, zpow_neg]
  exact Equiv.symm_apply_eq _

open Classical in
lemma mem_lane {w r a} :
    a ∈ lane P w r ↔ a ∈ w ∧ row P a = r := Multiset.mem_filter

end

open Classical in
lemma fold_eq (hp : P.L = L p) (x : StepProfile G) (hs : s ∈ shell p) (r) :
    P.fold x s r = ∑' a, weight p x s a * if row P a = r then 1 else 0 := by
  rw [(summable_weight_mul _ hs _).tsum_prod, PhaseData.fold, StepProfile.fold]
  simp [weight, rise, PhaseData.raw_apply, hp, row_eq]

lemma lane_sketch (hp : P.L = L p) (x : StepProfile G) (N) (hs : s ∈ shell p) (r) :
    ((lane P (sketch p x N s) r).card : ℝ) = P.fold (snapped x N) s r := by
  rw [lane, ← pair_piece, pair_sketch _ _ hs, fold_eq P hp _ hs]

lemma lane_sketch_le (hp : P.L = L p) (x : StepProfile G) {N} (hN : 0 ≤ N)
    (hs : s ∈ shell p) (r) :
    ((lane P (sketch p x N s) r).card : ℝ) ≤ N * P.fold x s r := by
  rw [lane_sketch _ hp _ _ hs]
  refine (P.fold_mono (hp.symm ▸ L_pos p) (snapped_le x hN) s r).trans ?_
  rw [PhaseData.fold_scale, max_eq_left hN]

lemma le_lane_sketch (hp : P.L = L p) (x : StepProfile G) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ N s, s ∈ shell p → ∀ r,
      (N-C) * P.fold x s r ≤ ((lane P (sketch p x N s) r).card : ℝ) := by
  obtain ⟨C,hC,h⟩ := scale_le_snapped x
  refine ⟨C,hC,?_⟩
  intro N s hs r
  rw [lane_sketch _ hp _ _ hs]
  refine le_trans ?_ (P.fold_mono (hp.symm ▸ L_pos p) (h N) s r)
  rw [PhaseData.fold_scale]
  exact mul_le_mul_of_nonneg_right (le_max_left ..) (P.fold_nonneg ..)

end

end OAI.NumberTheory.Langlands.WeightMonodromy.Mesh
