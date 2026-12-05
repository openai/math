module

public import OAI.Yamabe.Surgery.Pants.CollarData
public import OAI.Yamabe.Surgery.Pants.SurfaceTopology

namespace OAI

/-!
# Collar charts on a pair of pants

Two half-turns parametrize each cuff. The parametrizations agree on the
doubling seams. Reflection in a seam extends either parametrization to an
open neighborhood of the endpoints. This gives continuous charts and
inverses on the cuff collars.

The seam collars lie in the extended front panel. Near a crossing, the
transition between the seam and cuff charts is a change of Klein coordinates.
-/

public section

noncomputable section
namespace Yamabe.Surgery.Pants
open Klein Topology

local notation "B" => ℝ × ℝ
local notation "A" => AddCircle (1 : ℝ)
variable (i j : Fin 3) (b : Bool) (y : Pants)

/-! ## The two half turns -/

theorem exists_cAngle (a : A) :
    ∃ b t, |t| ≤ 1/4 ∧ a = (cAngle b i t : A) := by
  have ha := Set.mem_univ a
  rw [← AddCircle.coe_image_Icc_eq 1 (-(1/4) - mark i)] at ha
  obtain ⟨r, ⟨hr, hr'⟩, rfl⟩ := ha
  rcases le_total (r + mark i) (1/4) with h|h
  · refine ⟨false, r + mark i, abs_le.mpr ⟨by linarith, h⟩, ?_⟩
    simp [cAngle]
  · refine ⟨true, 1/2 - (r + mark i), abs_le.mpr ⟨by linarith, by linarith⟩, ?_⟩
    simp [cAngle]

private lemma norm_delta {t : ℝ} (ht : |t| ≤ 1/4) :
    ‖((1/4 - mark i : ℝ) : A) - cAngle b i t‖ = 1/4 - t := by
  rw [abs_le] at ht
  have h : |(1/4 - mark i) - cAngle b i t| = 1/4 - t := by
    cases b
    · change |(1/4 - mark i) - (t - mark i)| = _
      rw [abs_of_nonneg (by linarith)]
      ring
    · change |(1/4 - mark i) - ((1/2 - t) - mark i)| = _
      rw [abs_of_nonpos (by linarith)]
      ring
  rw [← AddCircle.coe_sub]
  refine ((AddCircle.norm_coe_eq_abs_iff _ one_ne_zero).mpr ?_).trans h
  rw [h, abs_one]
  linarith

private lemma opposite {t : ℝ} (ht : |t| ≤ 1/4) :
    (cAngle true i t : A) = cAngle false i t ↔ t = 1/4 ∨ t = -(1/4) := by
  rw [← sub_eq_zero, ← AddCircle.coe_sub,
    show cAngle true i t - cAngle false i t = 1/2 - 2*t by simp [cAngle]; ring]
  rw [abs_le] at ht
  rcases ht.1.eq_or_lt with h|h
  · rw [← h]
    norm_num
  rw [AddCircle.coe_eq_zero_iff_of_mem_Ico ⟨by linarith, by linarith⟩, or_iff_left h.ne']
  constructor <;> intro <;> linarith

private lemma angle_eq {b b' : Bool} {t t' : ℝ} (ht : |t| ≤ 1/4) (ht' : |t'| ≤ 1/4) :
    (cAngle b i t : A) = cAngle b' i t' ↔
    t = t' ∧ (b = b' ∨ t = 1/4 ∨ t = -(1/4)) := by
  by_cases he : t = t'
  · subst t'
    rw [and_iff_right rfl]
    cases b <;> cases b'
    · simp
    · rw [eq_comm, opposite i ht]
      simp
    · rw [opposite i ht]
      simp
    · simp
  refine iff_of_false (fun h => he ?_) (fun hs => he hs.1)
  have u := norm_delta i b ht
  rw [h, norm_delta i b' ht'] at u
  exact sub_right_inj.mp u.symm

private lemma angle_perm (f : Bool) (σ : Equiv.Perm (Fin 3)) (θ t : ℝ)
    (h : (θ : A) = cAngle b i t) :
    (cAngle f (σ i) (sg σ * (θ + mark i)) : A) =
      cAngle (xor f b) (σ i) (sg σ * t) := by
  have half : -((1/2 : ℝ) : A) = ((1/2 : ℝ) : A) := by
    rw [neg_eq_iff_add_eq_zero, ← AddCircle.coe_add]
    norm_num
  rw [cAngle, cAngle, AddCircle.coe_sub, AddCircle.coe_sub, sub_left_inj]
  have hm : ((θ + mark i : ℝ) : A) = ((if b then 1/2 - t else t : ℝ) : A) := by
    rw [AddCircle.coe_add, h, cAngle, AddCircle.coe_sub, sub_add_cancel]
  have hm' : ((sg σ * (θ + mark i) : ℝ) : A) =
      ((if b then 1/2 - sg σ * t else sg σ * t : ℝ) : A) := by
    rcases show sg σ = 1 ∨ sg σ = -1 by unfold sg; split <;> simp with h|h
    · simpa only [h, one_mul] using hm
    rw [h, neg_one_mul, neg_one_mul, AddCircle.coe_neg, hm]
    split
    · rw [AddCircle.coe_sub, AddCircle.coe_sub, AddCircle.coe_neg,
          neg_sub', half]
    · rw [AddCircle.coe_neg]
  cases f
  · simpa using hm'
  rw [ite_eq_left rfl, AddCircle.coe_sub, hm']
  cases b <;> simp

private lemma angle_across_plus (t : ℝ) :
    (cAngle b i t : A) = cAngle (!b) i (1/2 - t) := by
  cases b <;> simp [cAngle]

private lemma angle_across_minus (t : ℝ) :
    (cAngle b i t : A) = cAngle (!b) i (-(1/2) - t) := by
  cases b
  · rw [show cAngle (!false) i (-(1/2)-t) = cAngle false i t + 1 by simp [cAngle]; ring,
        AddCircle.coe_add_period]
  · rw [show cAngle true i t = cAngle (!true) i (-(1/2)-t) + 1 by simp [cAngle]; ring,
        AddCircle.coe_add_period]

open Set Filter

/-! ## Depth and band gauges -/

private lemma pt_mem_D : y.coordinate ∈ D := y.coordinate_mem.1.1

theorem depth_gt : -width < depth i y :=
  y.coordinate_mem.1.2 i

theorem continuous_depth : Continuous (depth i) :=
  continuous_iff_continuousAt.mpr fun y =>
    ((contDiffAt_toCuff i (pt_mem_D y)).continuousAt.comp continuous_pt.continuousAt).fst

theorem isOpen_band : IsOpen (band i) :=
  isOpen_lt (continuous_depth i) continuous_const

theorem disjoint_band : i ≠ j → Disjoint (band i) (band j) :=
  fun h => disjoint_left.mpr fun _ hi hj =>
    (toCuff_apart (pt_mem_D _) hi).2 j h.symm |>.asymm hj

theorem core_iff : y ∈ core ↔ ∀ i, 0 ≤ depth i y :=
  mem_core_iff.trans (forall_congr' fun i => (toCuff_nonneg i (pt_mem_D y)).symm)

theorem interior_iff : y ∈ interior core ↔ ∀ i, 0 < depth i y := by
  rw [mem_interior_core]
  refine forall_congr' fun i => ?_
  unfold depth
  rw [lt_iff_le_and_ne, lt_iff_le_and_ne, toCuff_nonneg i (pt_mem_D y)]
  exact and_congr Iff.rfl (not_congr ((toCuff_zero i (pt_mem_D y)).symm.trans eq_comm))

theorem frontier_iff : y ∈ frontier core ↔ ∃ i, depth i y = 0 :=
  mem_frontier_core.trans (exists_congr fun i => (toCuff_zero i (pt_mem_D y)).symm)

theorem seamDepth_nonneg : 0 ≤ seamDepth i y :=
  (toSeam_nonneg i (pt_mem_D y)).mpr (y.coordinate_mem.2 i)

theorem continuous_seamDepth : Continuous (seamDepth i) :=
  continuous_iff_continuousAt.mpr fun y =>
    ((contDiffAt_toSeam i (pt_mem_D y)).continuousAt.comp continuous_pt.continuousAt).fst

theorem isOpen_seamCollar : IsOpen (seamCollar i) :=
  isOpen_lt (continuous_seamDepth i) continuous_const

theorem disjoint_seamCollar : i ≠ j → Disjoint (seamCollar i) (seamCollar j) :=
  fun h => disjoint_left.mpr fun _ hi hj =>
    (toSeam_apart (pt_mem_D _) hi).2 j h.symm |>.asymm hj

theorem seamCollar_disjoint_band : Disjoint (seamCollar i) (band i) :=
  disjoint_left.mpr fun _ he hf =>
    (toSeam_apart (pt_mem_D _) he).1.asymm hf

theorem edge_iff : y ∈ edge i ↔ seamDepth i y = 0 :=
  (toSeam_zero i (pt_mem_D y)).symm

theorem continuous_boundary : Continuous boundary :=
  Continuous.finset_inf'_apply _ (fun i _ => continuous_depth i)

theorem core_boundary : y ∈ core ↔ 0 ≤ boundary y := by
  simp [core_iff, boundary, Finset.le_inf'_iff]

theorem interior_boundary : y ∈ interior core ↔ 0 < boundary y := by
  simp [interior_iff, boundary, Finset.lt_inf'_iff]

theorem frontier_boundary : y ∈ frontier core ↔ boundary y = 0 := by
  rw [isClosed_core.frontier_eq, Set.mem_sdiff, core_boundary, interior_boundary, not_lt,
      and_comm, le_antisymm_iff]

theorem boundary_gt : -width < boundary y :=
  (Finset.lt_inf'_iff _).mpr fun i _ => depth_gt i y

theorem boundary_band : y ∈ band i → boundary y = depth i y := by
  intro hi
  refine le_antisymm (Finset.inf'_le _ (Finset.mem_univ i)) (Finset.le_inf' _ _ ?_)
  intro j _
  rcases eq_or_ne j i with rfl | h
  · exact le_rfl
  · exact (lt_trans hi ((toCuff_apart (pt_mem_D y) hi).2 j h)).le

theorem boundary_exists_band : boundary y < width → ∃ i, y ∈ band i := by
  simp only [boundary, Finset.inf'_lt_iff]
  rintro ⟨i, _, h⟩
  exact ⟨i, h⟩

private lemma labels : j = i ∨ j = i+1 ∨ j = i-1 := by
  revert i j
  decide

/-! ## Cuff computations on a half -/

theorem fromCuff_half (p t : ℝ) :
    |p| < width → |t| ≤ 1/4 → fromCuff i (p, t) ∈ half :=
  fun hp ht =>
    (fromCuff_mem_half i (w := (p, t)) (abs_lt.mp hp).2).mpr ⟨(abs_lt.mp hp).1, ht⟩

private lemma fromCuff_seam (p t : ℝ) (hp : p < width) :
    q j (fromCuff i (p, t)) = -1 ↔
      j = i+1 ∧ t = 1/4 ∨ j = i-1 ∧ t = -(1/4) := by
  have md := fromCuff_mem_D i (p, t)
  rw [← toSeam_zero j md]
  constructor
  · intro h
    rcases labels i j with hji|hji|hji <;> subst j
    · have sep := (toSeam_apart md (i := i) (h.trans_lt width_pos)).1
      rw [toCuff_fromCuff] at sep
      exact (sep.asymm hp).elim
    · rw [toSeam_fromCuff_next, bd_eq_zero] at h
      exact Or.inl ⟨rfl, h⟩
    · rw [toSeam_fromCuff_prev, bd_eq_zero, neg_eq_iff_eq_neg] at h
      exact Or.inr ⟨rfl, h⟩
  · rintro (⟨rfl, rfl⟩|⟨rfl, rfl⟩)
    · rw [toSeam_fromCuff_next, bd_eq_zero]
    · rw [toSeam_fromCuff_prev, bd_eq_zero]
      simp

private lemma fromCuff_seams (p t : ℝ) (hp : p < width) :
    (∃ j, q j (fromCuff i (p, t)) = -1) ↔ t = 1/4 ∨ t = -(1/4) := by
  simp [fromCuff_seam i _ p t hp, exists_or]

/-- The identification on the two half-turns is exactly the identification
in the double. -/
private lemma panels_eq (b c : Bool) {p t t' : ℝ}
    (hp : |p| < width) (ht : |t| ≤ 1/4) (ht' : |t'| ≤ 1/4) :
    panel b (fromCuff i (p, t)) = panel c (fromCuff i (p, t')) ↔
      (cAngle b i t : A) = cAngle c i t' := by
  have inj : Function.Injective (fromCuff i) := Function.LeftInverse.injective (toCuff_fromCuff i)
  rw [panel_eq_panel_half b c (fromCuff_half i _ _ hp ht) (fromCuff_half i _ _ hp ht'),
      angle_eq i ht ht', fromCuff_seams i _ _ (abs_lt.mp hp).2, inj.eq_iff,
      Prod.mk.injEq, and_iff_right rfl]

private lemma cuff_half {p t : ℝ} (hp : |p| < width) (ht : |t| ≤ 1/4) :
    cuff i (p, cAngle b i t) = panel b (fromCuff i (p, t)) := by
  let P (y : Pants) := ∃ c t', |t'| ≤ 1/4 ∧ (cAngle c i t' : A) = cAngle b i t ∧
    y = panel c (fromCuff i (p, t'))
  have ex : ∃ y, P y := ⟨_, b, t, ht, rfl, rfl⟩
  obtain ⟨c, t', ht', same, h⟩ := Classical.epsilon_spec ex
  exact h.trans ((panels_eq i c b hp ht' ht).mpr same)

variable {x : ℝ × A}

theorem depth_cuff : |x.1| < width → depth i (cuff i x) = x.1 := by
  obtain ⟨p, a⟩ := x
  obtain ⟨b, t, ht, rfl⟩ := exists_cAngle i a
  intro hp
  rw [cuff_half i b hp ht, depth, pt_panel b (fromCuff_half i _ _ hp ht), toCuff_fromCuff]

theorem cuff_mem_band : |x.1| < width → cuff i x ∈ band i :=
  fun hx => (depth_cuff i hx).trans_lt (abs_lt.mp hx).2

theorem boundary_cuff : |x.1| < width → boundary (cuff i x) = x.1 :=
  fun hx => (boundary_band i _ (cuff_mem_band i hx)).trans (depth_cuff i hx)

theorem cuff_core :
    |x.1| < width → (cuff i x ∈ core ↔ 0 ≤ x.1) := by
  intro hx
  rw [core_boundary, boundary_cuff i hx]

theorem cuff_interior :
    |x.1| < width → (cuff i x ∈ interior core ↔ 0 < x.1) := by
  intro hx
  rw [interior_boundary, boundary_cuff i hx]

theorem cuff_frontier :
    |x.1| < width → (cuff i x ∈ frontier core ↔ x.1 = 0) := by
  intro hx
  rw [frontier_boundary, boundary_cuff i hx]

theorem cuff_injective {z : ℝ × A} :
    |x.1| < width → |z.1| < width →
    (cuff i x = cuff j z ↔ i = j ∧ x = z) := by
  intro hx hz
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hi : i = j := by
    by_contra h
    exact (disjoint_band i j h).notMem_of_mem_left (cuff_mem_band i hx) (he ▸ cuff_mem_band j hz)
  subst j
  refine ⟨rfl, ?_⟩
  have same : x.1 = z.1 := by rw [← depth_cuff i hx, ← depth_cuff i hz, he]
  obtain ⟨p, a⟩ := x
  obtain ⟨p', a'⟩ := z
  change p = p' at same
  subst p'
  obtain ⟨b, t, ht, rfl⟩ := exists_cAngle i a
  obtain ⟨c, t', ht', rfl⟩ := exists_cAngle i a'
  rw [cuff_half i b hx ht, cuff_half i c hx ht', panels_eq i b c hx ht ht'] at he
  rw [he]

private lemma cuff_surjective_side (hy : y ∈ band i) (hb : y ∈ side b) :
    ∃ p t, |p| < width ∧ |t| ≤ 1/4 ∧ cuff i (p, cAngle b i t) = y := by
  have hf := fromCuff_toCuff i (pt_mem_D y)
  have hm := (fromCuff_mem_half i (w := toCuff i y.coordinate) hy).mp (hf.symm ▸ y.coordinate_mem)
  have hp := abs_lt.mpr ⟨hm.1, hy⟩
  refine ⟨_, _, hp, hm.2, ?_⟩
  rw [cuff_half i b hp hm.2, Prod.eta, hf, panel_pt hb]

private lemma inverseCollar_spec (hy : y ∈ band i) :
    |(inverseCollar i y).1| < width ∧ cuff i (inverseCollar i y) = y := by
  obtain ⟨b, hb⟩ := exists_side y
  obtain ⟨p, t, hp, _, he⟩ := cuff_surjective_side i b y hy hb
  exact Classical.epsilon_spec (show ∃ x : ℝ × A, |x.1| < width ∧ cuff i x = y
    from ⟨(p, cAngle b i t), hp, he⟩)

theorem inverseCollar_width : y ∈ band i → |(inverseCollar i y).1| < width :=
  fun hy => (inverseCollar_spec i y hy).1

theorem cuff_inverseCollar : y ∈ band i → cuff i (inverseCollar i y) = y :=
  fun hy => (inverseCollar_spec i y hy).2

theorem inverseCollar_fst : y ∈ band i → (inverseCollar i y).1 = depth i y := by
  intro hy
  rw [← depth_cuff i (inverseCollar_width i y hy), cuff_inverseCollar i y hy]

theorem inverseCollar_cuff : |x.1| < width → inverseCollar i (cuff i x) = x := by
  intro hx
  obtain ⟨hp, he⟩ := inverseCollar_spec i _ (cuff_mem_band i hx)
  exact ((cuff_injective i i hp hx).mp he).2

theorem frontier_iff_cuff : y ∈ frontier core ↔ ∃ i a, y = cuff i (0, a) := by
  constructor
  · intro hy
    obtain ⟨i, hi⟩ := (frontier_iff y).mp hy
    have hb : y ∈ band i := hi.trans_lt width_pos
    refine ⟨i, (inverseCollar i y).2, ?_⟩
    rw [← hi, ← inverseCollar_fst i y hb, Prod.eta, cuff_inverseCollar i y hb]
  · rintro ⟨i, a, rfl⟩
    exact (cuff_frontier i (by simpa using width_pos)).mpr rfl

theorem cuff_side :
    |x.1| < width → (cuff i x ∈ side b ↔ ∃ t, |t| ≤ 1/4 ∧ x.2 = ↑(cAngle b i t)) := by
  obtain ⟨p, a⟩ := x
  intro hx
  constructor
  · intro hb
    obtain ⟨q, t, hq, ht, he⟩ := cuff_surjective_side i b _ (cuff_mem_band i hx) hb
    exact ⟨t, ht, congrArg Prod.snd ((cuff_injective i i hx hq).mp he.symm).2⟩
  · rintro ⟨t, ht, ha⟩
    change a = _ at ha
    rw [ha, cuff_half i b hx ht]
    exact panel_mem_side b (fromCuff_half i _ _ hx ht)

theorem cuff_edge :
    |x.1| < width → (cuff i x ∈ edge j ↔
      j = i+1 ∧ x.2 = ((1/4 - mark i : ℝ) : A) ∨
      j = i-1 ∧ x.2 = ((-(1/4) - mark i : ℝ) : A)) := by
  obtain ⟨p, a⟩ := x
  obtain ⟨b, t, ht, rfl⟩ := exists_cAngle i a
  intro hx
  rw [cuff_half i b hx ht, panel_edge_iff b (half_subset_W (fromCuff_half i _ _ hx ht)),
    fromCuff_seam i j p t (abs_lt.mp hx).2]
  change _ ↔
    j = i+1 ∧ (cAngle b i t : A) = cAngle false i (1/4) ∨
    j = i-1 ∧ (cAngle b i t : A) = cAngle false i (-(1/4))
  rw [angle_eq i ht (by norm_num), angle_eq i ht (by norm_num)]
  tauto

/-! ## Extending a cuff computation across a seam -/

theorem cuff_panel (p t : ℝ) :
    |p| < width → fromCuff i (p, t) ∈ W →
    cuff i (p, cAngle b i t) = panel b (fromCuff i (p, t)) := by
  intro hp hw
  have across (j : Fin 3) (u : ℝ)
      (hneg : (toSeam j (fromCuff i (p, t))).1 ≤ 0)
      (hr : reflect j (fromCuff i (p, t)) = fromCuff i (p, u))
      (ha : (cAngle b i t : A) = cAngle (!b) i u) :
      cuff i (p, cAngle b i t) = panel b (fromCuff i (p, t)) := by
    have hm := reflect_mem_half hw hneg
    rw [hr] at hm
    have hu := ((fromCuff_mem_half i (w := (p, u)) (abs_lt.mp hp).2).mp hm).2
    rw [ha, cuff_half i _ hp hu, ← hr, panel_reflect _ hw (hneg.trans_lt width_pos),
        Bool.not_not]
  rcases le_total (1/4) t with ht | ht
  · refine across (i+1) _ ?_ (reflect_fromCuff_next i _) (angle_across_plus i b t)
    rw [toSeam_fromCuff_next, ← not_lt, bd_pos]
    exact not_lt.mpr ht
  rcases le_total (1/4) (-t) with ht' | ht'
  · refine across (i-1) _ ?_ (reflect_fromCuff_prev i _) ?_
    · rw [toSeam_fromCuff_prev, ← not_lt, bd_pos]
      exact not_lt.mpr ht'
    · simpa only [neg_div] using angle_across_minus i b t
  exact cuff_half i b hp (abs_le.mpr ⟨neg_le.mp ht', ht⟩)

theorem cuff_panel_local (r : ℝ × ℝ) :
    |r.1| < width → |r.2| ≤ 1/4 →
    ∀ᶠ s in 𝓝 r, cuff i (s.1, cAngle b i s.2) = panel b (fromCuff i s) := by
  intro hp ht
  have hw := half_subset_W (fromCuff_half i _ _ hp ht)
  filter_upwards [((contDiff_fromCuff i).continuous.continuousAt (x := r)).eventually_mem
      (isOpen_W.mem_nhds hw),
    (isOpen_lt continuous_fst.abs continuous_const).eventually_mem (x := r) hp]
    with s hs hp'
  exact cuff_panel i b _ _ hp' hs

/-! ## Ear computations -/

variable {z : ℝ × ℝ}

theorem isOpen_seamDomain : IsOpen seamDomain := by
  change IsOpen ({x : B | |x.1| < width} ∩
    ({x | -width < bd x.1 (-x.2)} ∩ {x | -width < bd x.1 x.2}))
  refine (isOpen_lt continuous_fst.abs continuous_const).inter
    ((isOpen_lt continuous_const ?_).inter (isOpen_lt continuous_const ?_))
  all_goals unfold bd; fun_prop

theorem mem_seamDomain : |z.1| < width → |z.2| ≤ 1/4 → z ∈ seamDomain := by
  intro hp ht
  have hw := neg_lt_zero.mpr width_pos
  exact ⟨hp, hw.trans_le ((bd_nonneg _ _).mpr ((neg_le.mp (abs_le.mp ht).1))),
    hw.trans_le ((bd_nonneg _ _).mpr (abs_le.mp ht).2)⟩

private lemma seamDomain_iff (hp : |z.1| < width) :
    z ∈ seamDomain ↔ fromSeam i (-z) ∈ W := by
  rw [fromSeam_mem_W i (by simpa using hp)]
  simp [seamDomain, hp, bd_neg]

theorem fromSeam_mem : z ∈ seamDomain → fromSeam i (-z) ∈ W :=
  fun hz => (seamDomain_iff i hz.1).mp hz

private lemma toSeam_neg_lt (hz : z ∈ seamDomain) :
    (toSeam i (fromSeam i (-z))).1 < width := by
  rw [toSeam_fromSeam, Prod.fst_neg]
  exact neg_lt.mp (abs_lt.mp hz.1).1

private lemma toSeam_seamChart (hz : z ∈ seamDomain) :
    toSeam i (seamChart i z).coordinate = (|z.1|, -z.2) := by
  rw [seamChart, toSeam_panel false (fromSeam_mem i hz) (toSeam_neg_lt i hz), toSeam_fromSeam]
  simp

theorem seamDepth_seamChart : z ∈ seamDomain → seamDepth i (seamChart i z) = |z.1| :=
  fun hz => congrArg Prod.fst (toSeam_seamChart i hz)

theorem seamChart_mem_seamCollar : z ∈ seamDomain → seamChart i z ∈ seamCollar i :=
  fun hz => (seamDepth_seamChart i hz).trans_lt hz.1

theorem seamChart_injective {w : ℝ × ℝ} :
    z ∈ seamDomain → w ∈ seamDomain → (seamChart i z = seamChart j w ↔ i = j ∧ z = w) := by
  intro hz hw
  refine ⟨fun he => ?_, by rintro ⟨rfl, rfl⟩; rfl⟩
  have hi : i = j := by
    by_contra h
    exact (disjoint_seamCollar i j h).notMem_of_mem_left (seamChart_mem_seamCollar i hz)
      (he ▸ seamChart_mem_seamCollar j hw)
  subst j
  have hinj := Function.LeftInverse.injective (toSeam_fromSeam i)
  exact ⟨rfl, neg_injective (hinj (injOn_panel false (fromSeam_mem i hz) (fromSeam_mem i hw) he))⟩

private lemma seamChart_surjective (hy : y ∈ seamCollar i) :
    ∃ z ∈ seamDomain, seamChart i z = y := by
  have hw := half_subset_W y.coordinate_mem
  have hp : |(toSeam i y.coordinate).1| < width := by
    rw [abs_of_nonneg (show 0 ≤ (toSeam i y.coordinate).1 from seamDepth_nonneg i y)]
    exact hy
  obtain ⟨_ | _, hs⟩ := exists_side y
  · refine ⟨-toSeam i y.coordinate, ?_, ?_⟩
    · rw [seamDomain_iff i (by simpa), neg_neg, fromSeam_toSeam i (pt_mem_D y)]
      exact hw
    · rw [seamChart, neg_neg, fromSeam_toSeam i (pt_mem_D y), panel_pt hs]
  · refine ⟨-(-(toSeam i y.coordinate).1, (toSeam i y.coordinate).2), ?_, ?_⟩
    · rw [seamDomain_iff i (by simpa), neg_neg]
      exact reflect_mem_W hw hy
    · rw [seamChart, neg_neg]
      exact (panel_reflect false hw hy).trans (panel_pt hs)

theorem inverseSeamChart_mem : y ∈ seamCollar i → inverseSeamChart i y ∈ seamDomain :=
  fun hy => (Classical.epsilon_spec (seamChart_surjective i y hy)).1

theorem seamChart_inverseSeamChart : y ∈ seamCollar i → seamChart i (inverseSeamChart i y) = y :=
  fun hy => (Classical.epsilon_spec (seamChart_surjective i y hy)).2

theorem inverseSeamChart_seamChart : z ∈ seamDomain → inverseSeamChart i (seamChart i z) = z := by
  intro hz
  have hy := seamChart_mem_seamCollar i hz
  exact ((seamChart_injective i i (inverseSeamChart_mem i _ hy) hz).mp (seamChart_inverseSeamChart i _ hy)).2

theorem seamChart_front : z ∈ seamDomain → (seamChart i z ∈ side false ↔ z.1 ≤ 0) := by
  intro hz
  rw [seamChart, panel_side_iff false (fromSeam_mem i hz),
      fromSeam_mem_half i (w := -z) (neg_lt.mp (abs_lt.mp hz.1).1),
      and_iff_left (fromSeam_mem i hz).1, Prod.fst_neg, neg_nonneg]

theorem seamChart_back : z ∈ seamDomain → (seamChart i z ∈ side true ↔ 0 ≤ z.1) := by
  intro hz
  have hw := fromSeam_mem i hz
  change seamChart i z ∈ side (!false) ↔ _
  rw [seamChart, panel_side_other_iff false hw]
  constructor
  · rintro ⟨j, hj⟩
    rcases eq_or_ne j i with rfl | h
    · simpa [toSeam_fromSeam] using hj
    · exact ((width_pos.trans ((toSeam_apart (W_subset_D hw) (toSeam_neg_lt i hz)).2 j h)).not_ge hj).elim
  · intro hp
    exact ⟨i, by simpa [toSeam_fromSeam]⟩

theorem seamChart_edge : z ∈ seamDomain → (seamChart i z ∈ edge j ↔ i = j ∧ z.1 = 0) := by
  intro hz
  rw [edge_iff]
  rcases eq_or_ne i j with rfl | h
  · simp [seamDepth_seamChart i hz]
  exact iff_of_false
    (fun he => (disjoint_seamCollar i j h).notMem_of_mem_left (seamChart_mem_seamCollar i hz)
      (he.trans_lt width_pos)) (fun s => h s.1)

private lemma pt_seamChart (hz : z ∈ seamDomain) :
    (seamChart i z).coordinate = fromSeam i (|z.1|, -z.2) := by
  rw [← toSeam_seamChart i hz, fromSeam_toSeam i (pt_mem_D _)]

private lemma bd_abs (p t : ℝ) : bd |p| t = bd p t := by simp [bd]

theorem depth_seamChart_start :
    z ∈ seamDomain → depth (i+1) (seamChart i z) = bd z.1 (-z.2) := by
  intro hz
  rw [depth, pt_seamChart i hz, toCuff_fromSeam_next, bd_abs]

theorem depth_seamChart_finish :
    z ∈ seamDomain → depth (i-1) (seamChart i z) = bd z.1 z.2 := by
  intro hz
  rw [depth, pt_seamChart i hz, toCuff_fromSeam_prev, bd_abs, neg_neg]

theorem seamChart_core : z ∈ seamDomain → (seamChart i z ∈ core ↔ |z.2| ≤ 1/4) := by
  intro hz
  change (seamChart i z).coordinate ∈ hex ↔ _
  rw [pt_seamChart i hz, fromSeam_mem_hex i hz.1]
  simp

theorem seamChart_interior : z ∈ seamDomain → (seamChart i z ∈ interior core ↔ |z.2| < 1/4) := by
  intro hz
  rw [interior_iff]
  have hpos : 0 < depth i (seamChart i z) :=
    width_pos.trans (toSeam_apart (pt_mem_D _) (seamChart_mem_seamCollar i hz)).1
  rw [abs_lt, ← neg_lt, ← bd_pos z.1 (-z.2), ← bd_pos z.1 z.2,
      ← depth_seamChart_start i hz, ← depth_seamChart_finish i hz]
  refine ⟨fun h => ⟨h _, h _⟩, fun h j => ?_⟩
  rcases labels i j with rfl | rfl | rfl
  · exact hpos
  · exact h.1
  · exact h.2

theorem seamChart_frontier : z ∈ seamDomain → (seamChart i z ∈ frontier core ↔ |z.2| = 1/4) := by
  intro hz
  rw [isClosed_core.frontier_eq, Set.mem_sdiff, seamChart_core i hz, seamChart_interior i hz,
      not_lt, le_antisymm_iff]

/-! ## Transition at a cuff-ear crossing -/

private lemma panel_cuff_iff {u : B} (hu : u ∈ W) (hx : |x.1| < width) :
    panel false u = cuff i x ↔
      x.1 = (toCuff i u).1 ∧ x.2 = (((toCuff i u).2 - mark i : ℝ) : A) := by
  obtain ⟨p, a⟩ := x
  change |p| < width at hx
  change _ ↔ p = _ ∧ a = _
  by_cases hp : p = (toCuff i u).1
  · subst p
    have he := fromCuff_toCuff i (W_subset_D hu)
    have hc := cuff_panel i false _ (toCuff i u).2 hx (by rw [Prod.eta, he]; exact hu)
    rw [Prod.eta, he] at hc
    rw [← hc, cuff_injective i i hx hx, Prod.mk.injEq]
    simp [cAngle, eq_comm]
  refine iff_of_false (fun he => ?_) (fun h => hp h.1)
  have hd : depth i (panel false u) = p := by rw [he]; exact depth_cuff i hx
  rcases toCuff_panel false hu i with h | h
  · exact hp (hd.symm.trans h)
  · exact (abs_lt.mp hx).2.asymm (h.1.trans_eq hd)

theorem seamChart_eq_cuff_start :
    z ∈ seamDomain → |x.1| < width →
    (seamChart i z = cuff (i+1) x ↔
       x.1 = bd z.1 (-z.2) ∧ x.2 = ((-(1/4) - dev z.1 x.1 - mark (i+1) : ℝ) : A)) := by
  intro hz hx
  rw [seamChart, panel_cuff_iff (i+1) (fromSeam_mem i hz) hx]
  have ht := toSeam_fromCuff_prev (i+1) (toCuff (i+1) (fromSeam i (-z)))
  rw [add_sub_cancel_right, fromCuff_toCuff _ (fromSeam_mem_D _ _), toSeam_fromSeam, Prod.fst_neg, eq_comm,
      bd_eq_iff, neg_div, Real.arsinh_neg, neg_div, sub_neg_eq_add,
      neg_eq_iff_eq_neg, neg_add'] at ht
  rw [ht, toCuff_fromSeam_next, Prod.fst_neg, bd_neg, Prod.snd_neg]
  exact and_congr_right fun hp => by rw [hp]; rfl

theorem seamChart_eq_cuff_finish :
    z ∈ seamDomain → |x.1| < width →
    (seamChart i z = cuff (i-1) x ↔
       x.1 = bd z.1 z.2 ∧ x.2 = ((1/4 + dev z.1 x.1 - mark (i-1) : ℝ) : A)) := by
  intro hz hx
  rw [seamChart, panel_cuff_iff (i-1) (fromSeam_mem i hz) hx]
  have ht := toSeam_fromCuff_next (i-1) (toCuff (i-1) (fromSeam i (-z)))
  rw [sub_add_cancel, fromCuff_toCuff _ (fromSeam_mem_D _ _), toSeam_fromSeam, Prod.fst_neg, eq_comm,
      bd_eq_iff, neg_div, Real.arsinh_neg, neg_div, sub_neg_eq_add] at ht
  rw [ht, toCuff_fromSeam_prev, Prod.fst_neg, bd_neg, Prod.snd_neg, neg_neg]
  exact and_congr_right fun hp => by rw [hp]; rfl

/-! ## Symmetries -/

variable (σ : Equiv.Perm (Fin 3))

theorem depth_symm : depth (σ i) (symm σ b y) = depth i y := by
  unfold depth
  rw [pt_symm, toCuff_sym]

theorem seamDepth_symm : seamDepth (σ i) (symm σ b y) = seamDepth i y := by
  unfold seamDepth
  rw [pt_symm, toSeam_sym]

theorem symm_cuff (p θ : ℝ) :
    |p| < width →
    symm σ b (cuff i (p, θ)) =
    cuff (σ i) (p, cAngle b (σ i) (sg σ * (θ + mark i))) := by
  intro hp
  obtain ⟨c, t, ht, h⟩ := exists_cAngle i θ
  have hw := half_subset_W (fromCuff_half i _ _ hp ht)
  rw [angle_perm i c b σ θ t h, h, cuff_half i c hp ht, symm_panel σ b c hw]
  have hw' := (sym_mem_W σ _).mpr hw
  rw [sym_fromCuff] at hw' ⊢
  exact (cuff_panel _ _ _ _ hp hw').symm

theorem symm_seamChart :
    z ∈ seamDomain →
    symm σ b (seamChart i z) =
    seamChart (σ i) ((if b then -z.1 else z.1), sg σ * z.2) := by
  intro hz
  rw [seamChart, symm_panel σ b false (fromSeam_mem i hz), seamChart]
  cases b
  · rw [sym_fromSeam]
    simp
  · have hw := (sym_mem_W σ _).mpr (fromSeam_mem i hz)
    have hi : (toSeam (σ i) (sym σ (fromSeam i (-z)))).1 < width := by
      rw [toSeam_sym]
      exact toSeam_neg_lt i hz
    rw [show xor true false = (!false) from rfl, ← panel_reflect false hw hi,
        sym_fromSeam, reflect_fromSeam]
    simp

/-! ## Local continuity and openness -/

private lemma map_panel {u : B} (hu : u ∈ W) :
    map (panel b) (𝓝 u) = 𝓝 (panel b u) := by
  have hw := isOpen_W.mem_nhds hu
  refine le_antisymm ((continuousOn_panel b).continuousAt hw) <|
    le_map_iff.mpr fun s hs => ?_
  obtain ⟨t, ht, ho, hmem⟩ := mem_nhds_iff.mp (inter_mem hs hw)
  exact mem_of_superset
    ((isOpen_image_panel b (ht.trans inter_subset_right) ho).mem_nhds (mem_image_of_mem _ hmem))
    (image_mono (ht.trans inter_subset_left))

private lemma map_disk {f g : B → B} {u : B}
    (h : Continuous f) (hm : f u ∈ D) (hg : ContinuousAt g (f u))
    (hleft : g (f u) = u) (hright : ∀ {v}, v ∈ D → f (g v) = v) :
    map f (𝓝 u) = 𝓝 (f u) := by
  have le : map g (𝓝 (f u)) ≤ 𝓝 u := le_trans hg (le_of_eq (congrArg nhds hleft))
  have he : f ∘ g =ᶠ[𝓝 (f u)] id := (isOpen_D.eventually_mem hm).mono fun _ => hright
  refine le_antisymm h.continuousAt (le_trans ?_ (map_mono le))
  rw [map_map, map_congr he, map_id]

private lemma map_projection {f : ℝ → ℝ} (ho : IsOpenMap f) (hc : Continuous f) (u : B) :
    (𝓝 u).map (fun w => (w.1, (f w.2 : A))) = 𝓝 (u.1, (f u.2 : A)) :=
  (IsOpenMap.id.prodMap (QuotientAddGroup.isOpenMap_coe.comp ho)).map_nhds_eq
    (continuous_id.prodMap (QuotientAddGroup.continuous_mk.comp hc)).continuousAt

theorem map_cuff : |x.1| < width → (𝓝 x).map (cuff i) = 𝓝 (cuff i x) := by
  obtain ⟨p, a⟩ := x
  obtain ⟨b, t, ht, rfl⟩ := exists_cAngle i a
  intro hp
  have ho : IsOpenMap (cAngle b i) := by
    cases b
    · exact isOpenMap_sub_right _
    · exact (isOpenMap_sub_right _).comp (isOpenMap_sub_left _)
  have hc : Continuous (cAngle b i) := by unfold cAngle; cases b <;> simp <;> fun_prop
  have he : cuff i ∘ (fun w : B => (w.1, (cAngle b i w.2 : A))) =ᶠ[𝓝 (p, t)] panel b ∘ fromCuff i :=
    cuff_panel_local i b _ hp ht
  have md := fromCuff_mem_D i (p, t)
  rw [← map_projection ho hc (p, t), map_map, map_congr he, ← map_map,
    map_disk (contDiff_fromCuff i).continuous md (contDiffAt_toCuff i md).continuousAt
      (toCuff_fromCuff i _) (fromCuff_toCuff i),
    map_panel b (half_subset_W (fromCuff_half i _ _ hp ht)), cuff_half i b hp ht]

theorem map_cuffL : |z.1| < width → (𝓝 z).map (cuffL i) = 𝓝 (cuffL i z) := by
  intro hp
  change map (cuff i ∘ fun w : B => (w.1, ((id w.2 : ℝ) : A))) _ = _
  rw [← map_map, map_projection IsOpenMap.id continuous_id]
  exact map_cuff i hp

theorem map_seamChart : z ∈ seamDomain → (𝓝 z).map (seamChart i) = 𝓝 (seamChart i z) := by
  intro hz
  have md := fromSeam_mem_D i (-z)
  change map (panel false ∘ (fromSeam i ∘ Neg.neg)) _ = _
  rw [← map_map, ← map_map, (isOpenMap_neg B).map_nhds_eq continuous_neg.continuousAt,
    map_disk (contDiff_fromSeam i).continuous md (contDiffAt_toSeam i md).continuousAt
      (toSeam_fromSeam i _) (fromSeam_toSeam i)]
  exact map_panel false (fromSeam_mem i hz)

theorem continuousAt_cuff : |x.1| < width → ContinuousAt (cuff i) x :=
  fun h => (map_cuff i h).le

theorem continuousAt_cuffL : |z.1| < width → ContinuousAt (cuffL i) z :=
  fun h => (map_cuffL i h).le

theorem continuousAt_seamChart : z ∈ seamDomain → ContinuousAt (seamChart i) z :=
  fun h => (map_seamChart i h).le

private lemma continuous_inv {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    {f : X → Y} {g : Y → X} {b : Y} (hb : f (g b) = b)
    (hm : map f (𝓝 (g b)) = 𝓝 (f (g b))) (he : g ∘ f =ᶠ[𝓝 (g b)] id) :
    ContinuousAt g b := by
  rw [hb] at hm
  unfold ContinuousAt Tendsto
  rw [← hm, map_map, map_congr he, map_id]

theorem continuousAt_inverseCollar : y ∈ band i → ContinuousAt (inverseCollar i) y := by
  intro hy
  have hp := inverseCollar_width i y hy
  refine continuous_inv (cuff_inverseCollar i y hy) (map_cuff i hp) ?_
  exact ((isOpen_lt continuous_fst.abs continuous_const).eventually_mem hp).mono
    fun _ => inverseCollar_cuff i

theorem continuousAt_inverseSeamChart : y ∈ seamCollar i → ContinuousAt (inverseSeamChart i) y := by
  intro hy
  have hz := inverseSeamChart_mem i y hy
  exact continuous_inv (seamChart_inverseSeamChart i y hy) (map_seamChart i hz)
    ((isOpen_seamDomain.eventually_mem hz).mono fun _ => inverseSeamChart_seamChart i)

end Yamabe.Surgery.Pants

end

end

end OAI
