module

public import OAI.NumberTheory.Langlands.LampProof
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-!
# Edge lamps in BT cones

Limit an increasingly steep ramp centered at 0. Doubling the steepness
amounts to applying `lower`, so we get a lamp.
-/

noncomputable section

open OAI.Geometry.Langlands

open Set Filter Topology

namespace OAI.NumberTheory.Langlands.Lamp

open Langlands

section

variable {X : Type*} [Lattice X] [Ranked X] [RankCC X]

lemma glb_exists {s : Set X} (hs : s.Nonempty) (hb : BddBelow s) :
    ∃ y, IsGLB s y :=
  Ranked.exists_isLUB (α := Xᵒᵈ) s hs hb

lemma rank_conv {f : ℝ → X} {y} (hf : Antitone f) (hy : IsGLB (range f) y) :
    Tendsto (fun r => rdist (f r) y) atTop (𝓝 0) := by
  let := Ranked.metricSpace X
  let := RankMetric.infConvergenceClass X
  exact tendsto_iff_dist_tendsto_zero.mp (tendsto_atTop_isGLB hf hy)

variable [BT X] [MetricSpace X] [BTMetric X]

lemma edge_limit {f : ℝ → X} (hf : Antitone f) {a b} (h : ∀ r, f r ∈ Icc a b) :
    ∃ y ∈ Icc a b, IsGLB (range f) y ∧ Tendsto f atTop (𝓝 y) := by
  have ha : a ∈ lowerBounds (range f) := by rintro _ ⟨r,rfl⟩; exact (h r).1
  obtain ⟨y,hy⟩ := glb_exists (range_nonempty f) ⟨a,ha⟩
  have hy' : y ∈ Icc a b := ⟨hy.2 ha,(hy.1 (mem_range_self 0)).trans (h 0).2⟩
  exact ⟨y,hy',hy,tendsto_iff_dist_tendsto_zero.mpr
    ((BTMetric.tendsto_dist_iff_of_mem_Icc (.of_forall h) (.of_forall fun _ => hy')).mpr
      (rank_conv hf hy))⟩

end

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X] [MetricSpace X]

@[expose] public def pulse (x : X) (r : ℝ) : X :=
  shift (dilate r (x ⊓ 0)) 1 ⊔ 0

variable [BTMetric X] [BTCone X]

omit [BTMetric X] in
lemma pulse_mem (x : X) (r) : pulse x r ∈ Icc 0 (shift 0 1) := by
  have h : dilate r (x ⊓ 0) ≤ 0 := by
    simpa using BTCone.dilate_mono r (show x ⊓ 0 ≤ 0 from inf_le_right)
  exact ⟨le_sup_right, sup_le (shift_mono_left 1 h) (le_shift _ zero_le_one)⟩

omit [BTMetric X] in
lemma pulse_mono {x y : X} (h : x ≤ y) (r) : pulse x r ≤ pulse y r :=
  sup_le_sup (shift_mono_left _ (BTCone.dilate_mono r (inf_le_inf h le_rfl))) le_rfl

lemma pulse_anti (x : X) : Antitone (pulse x) := fun _ _ h =>
  sup_le_sup (shift_mono_left _ (antitone_dilate inf_le_right h)) le_rfl

lemma pulse_double (x : X) {r} (hr : 0 ≤ r) : lower (pulse x r) = pulse x (2*r) := by
  have h : (0:ℝ) ≤ 2 := by norm_num
  unfold pulse lower
  rw [dilate_sup,dilate_zero,dilate_shift _ h,dilate_dilate _ h hr,shift_sup,shift_shift,
    sup_assoc,sup_eq_right.mpr (shift_le (0:X) (by norm_num : (-1:ℝ) ≤ 0))]
  norm_num

omit [BTMetric X] in
lemma pulse_dilate (x : X) {r s} (hr : 0 ≤ r) (hs : 0 ≤ s) :
    pulse (dilate s x) r = pulse x (r*s) := by
  unfold pulse
  rw [← dilate_dilate _ hr hs,dilate_inf x,dilate_zero]

public lemma continuous_pulse (r) : Continuous (fun x : X => pulse x r) := by
  let := BTMetric.topologicalLattice X
  exact (BTMetric.continuous_shift.comp ((continuous_const.dilate
    (continuous_id.inf continuous_const)).prodMk continuous_const)).sup continuous_const

lemma continuous_lower : Continuous (lower : X → X) := by
  let := BTMetric.topologicalLattice X
  exact (BTMetric.continuous_shift.comp
    ((continuous_const.dilate continuous_id).prodMk continuous_const)).sup continuous_const

variable [RankCC X]

lemma exists_edge (x : X) :
    ∃ L : Lamp X, IsGLB (range (pulse x)) L.val ∧ Tendsto (pulse x) atTop (𝓝 L.val) := by
  obtain ⟨y,hy,g,h⟩ := edge_limit (pulse_anti x) (pulse_mem x)
  have q : lower y = y := by
    have h₁ : Tendsto (fun r => lower (pulse x r)) atTop (𝓝 (lower y)) :=
      (continuous_lower.tendsto y).comp h
    have h₂ : Tendsto (fun r => pulse x (2*r)) atTop (𝓝 y) :=
      h.comp (tendsto_id.const_mul_atTop (by norm_num))
    refine tendsto_nhds_unique (h₁.congr' ?_) h₂
    filter_upwards [eventually_ge_atTop 0] with r hr
    exact pulse_double x hr
  exact ⟨⟨y,(iff_lower hy.1 hy.2).mpr q⟩,g,h⟩

/-- The lamp indicating nonnegative part. -/
public def edge (x : X) : Lamp X := (exists_edge x).choose

public lemma glb_edge (x : X) : IsGLB (range (pulse x)) (edge x).val :=
  (exists_edge x).choose_spec.1

public lemma tendsto_pulse (x : X) : Tendsto (pulse x) atTop (𝓝 (edge x).val) :=
  (exists_edge x).choose_spec.2

public lemma edge_le (x : X) (r) : (edge x).val ≤ pulse x r :=
  (glb_edge x).1 (mem_range_self _)

public lemma le_edge {x y : X} (h : ∀ r, y ≤ pulse x r) : y ≤ (edge x).val :=
  (glb_edge x).2 (by rintro _ ⟨r,rfl⟩; exact h r)

public lemma edge_mono : Monotone (edge : X → Lamp X) :=
  fun _ _ h => le_edge fun r => (edge_le _ _).trans (pulse_mono h r)

public lemma edge_dilate (x : X) {s} (hs : 0 < s) : edge (dilate s x) = edge x := by
  refine val_injective (tendsto_nhds_unique ((tendsto_pulse (dilate s x)).congr' ?_)
    ((tendsto_pulse x).comp (tendsto_id.atTop_mul_const' hs)))
  filter_upwards [eventually_ge_atTop 0] with r hr
  exact pulse_dilate x hr hs.le

public lemma le_edge_limit {ι : Type*} {l : Filter ι} [NeBot l] {f : ι → X} {x : X}
    (hf : Tendsto f l (𝓝 x)) {u : Lamp X} (h : ∀ᶠ i in l, u ≤ edge (f i)) :
    u ≤ edge x := by
  let := BTMetric.orderClosedTopology X
  exact le_edge fun r => ge_of_tendsto (((continuous_pulse r).tendsto x).comp hf)
    (h.mono fun _ hi => le_trans (show u.val ≤ _ from hi) (edge_le _ _))

public lemma edge_top {x : X} (hx : 0 ≤ x) : edge x = ⊤ :=
  top_unique (le_edge fun _ => by simp [pulse, inf_eq_right.mpr hx])

lemma edge_ind (u : Lamp X) : edge (shift u.val (-1)) = u := by
  have h : shift u.val (-1) ≤ 0 := le_shift_iff.mp u.le_one
  have aux (n : ℕ) : pulse (shift u.val (-1)) (2^n) = u.val := by
    induction n with
    | zero => simp [pulse, inf_eq_left.mpr h, sup_eq_left.mpr u.nonneg]
    | succ n ih =>
      rw [pow_succ', ← pulse_double _ (by positivity), ih]
      exact (iff_lower u.nonneg u.le_one).mp u.isLamp
  apply val_injective
  have ht : Tendsto (fun n : ℕ => pulse (shift u.val (-1)) (2^n)) atTop
      (𝓝 (edge (shift u.val (-1))).val) :=
    (tendsto_pulse _).comp (tendsto_pow_atTop_atTop_of_one_lt (by norm_num))
  simp only [aux] at ht
  exact tendsto_nhds_unique ht tendsto_const_nhds

omit [RankCC X] in
lemma upper_iter (u : Lamp X) (n : ℕ) :
    dilate (2^n) u.val ⊓ shift 0 1 = u.val := by
  induction n with
  | zero => simpa using inf_eq_left.mpr u.le_one
  | succ n ih =>
    have e : upper (dilate (2^n) u.val ⊓ shift 0 1) = u.val := by
      rw [ih]
      exact (iff_upper u.nonneg u.le_one).mp u.isLamp
    have h : (0:ℝ) ≤ 2 := by norm_num
    unfold upper at e
    rw [dilate_inf,dilate_shift _ h,dilate_zero,inf_assoc,
      inf_eq_right.mpr (shift_mono_right _ (by norm_num : (1:ℝ) ≤ 2*1)),
      dilate_dilate _ h (by positivity)] at e
    rwa [pow_succ']

public lemma edge_ind_le (u : Lamp X) {t} (ht : 0 < t) : edge (shift u.val (-t)) ≤ u := by
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (1/t) (by norm_num : (1:ℝ) < 2)
  have h : 2^n * (-t) + 1 ≤ 0 := by linarith [(div_lt_iff₀ ht).mp hn]
  let x := shift u.val (-t)
  change (edge x).val ≤ u.val
  rw [← upper_iter u n]
  refine le_inf ((edge_le x (2^n)).trans ?_) (edge x).le_one
  have h₀ : 0 ≤ dilate (2^n) u.val := by
    simpa using BTCone.dilate_mono (2^n) u.nonneg
  refine sup_le ?_ h₀
  calc
    _ ≤ shift (dilate (2^n) x) 1 :=
      shift_mono_left _ (BTCone.dilate_mono _ inf_le_left)
    _ ≤ _ := by
      rw [dilate_shift u.val (by positivity),shift_shift]
      exact shift_le _ h

public lemma edge_ind_eq (u : Lamp X) {t} (ht : 0 < t) (ht' : t ≤ 1) :
    edge (shift u.val (-t)) = u :=
  le_antisymm (edge_ind_le u ht) ((edge_ind u).symm.le.trans
    (edge_mono (shift_mono_right _ (neg_le_neg ht'))))


lemma arm_le_chop {x : X} {u : Lamp X} (hu : u ≤ edge x) {s} (hs : 0 < s) :
    dilate s (shift u.val (-1)) ≤ chop 0 x s := by
  have h := BTCone.dilate_mono s (shift_mono_left (-1)
    (le_trans (show u.val ≤ _ from hu) (edge_le _ s⁻¹)))
  refine h.trans ?_
  dsimp only [pulse,chop]
  rw [shift_sup,shift_shift,add_neg_cancel,shift_zero,dilate_sup,
    dilate_dilate _ hs.le (inv_nonneg.mpr hs.le), mul_inv_cancel₀ hs.ne',one_dilate,
    dilate_shift _ hs.le,dilate_zero,mul_neg_one]
  exact sup_le_sup (inf_le_inf le_rfl (le_shift _ hs.le)) le_rfl

public lemma edge_inf [LampOK X] (x y : X) :
    edge (x ⊓ y) = edge x ⊓ edge y := by
  let := BTMetric.topologicalLattice X
  refine le_antisymm (le_inf (edge_mono inf_le_left) (edge_mono inf_le_right))
    (le_edge_limit ((continuous_inf.tendsto (x,y)).comp
      ((tendsto_chop 0 x).prodMk_nhds (tendsto_chop 0 y))) ?_)
  filter_upwards [eventually_gt_atTop 0] with s hs
  have h : dilate s (shift (edge x ⊓ edge y).val (-1)) ≤ chop 0 x s ⊓ chop 0 y s :=
    le_inf (arm_le_chop inf_le_left hs) (arm_le_chop inf_le_right hs)
  simpa only [Function.comp_apply,edge_dilate _ hs,edge_ind] using edge_mono h

end OAI.NumberTheory.Langlands.Lamp

/-!
# Realizing bounded families of lamps
-/
namespace OAI.NumberTheory.Langlands.Lamp

variable {X : Type*} [Lattice X] [Ranked X] [BT X] [Zero X] [MetricSpace X]

def arm (a b : ℝ) (u : Lamp X) : X := shift (dilate (b-a) u.val) a

variable [BTMetric X] [BTCone X] {a b s t : ℝ}

lemma arm_eq (u : Lamp X) (h : a ≤ b) :
    arm a b u = shift (dilate (b-a) (shift u.val (-1))) b := by
  rw [dilate_shift _ (sub_nonneg.mpr h),shift_shift,
      show (b-a)*(-1)+b=a by ring]
  rfl

omit [BTMetric X] in
lemma arm_min (u : Lamp X) : shift 0 a ≤ arm a b u :=
  shift_mono_left _ (by simpa using BTCone.dilate_mono (b-a) u.nonneg)

lemma arm_max (u : Lamp X) (h : a ≤ b) : arm a b u ≤ shift 0 b := by
  rw [arm_eq u h]
  exact shift_mono_left _ (by
    simpa using BTCone.dilate_mono (b-a) (le_shift_iff.mp u.le_one))

lemma cross (f : ℝ → Lamp X) (hf : Antitone f)
    (hs : s ∈ Ioc a b) (ht : t ∈ Ico a b) :
    arm a s (f s) ≤ arm t b (f t) := by
  rcases le_total s t with h | h
  · exact (arm_max _ hs.1.le).trans ((shift_mono_right _ h).trans (arm_min _))
  have hab : a ≤ b := hs.1.le.trans hs.2
  calc
    _ ≤ arm a b (f s) :=
      shift_mono_left _ (monotone_dilate (f s).nonneg (by linarith [hs.2]))
    _ ≤ arm a b (f t) :=
      shift_mono_left _ (BTCone.dilate_mono _ (hf h))
    _ ≤ _ := by
      rw [arm_eq _ hab,arm_eq _ ht.2.le]
      exact shift_mono_left _ (antitone_dilate (le_shift_iff.mp (f t).le_one)
        (by linarith [ht.1]))

variable [RankCC X]

@[expose] public def level (x : X) (t : ℝ) : Lamp X := edge (shift x (-t))

public lemma level_mono {x y : X} (h : x ≤ y) (t) : level x t ≤ level y t :=
  edge_mono (shift_mono_left _ h)

public lemma level_anti (x : X) : Antitone (level x) :=
  fun _ _ h => edge_mono (shift_mono_right _ (neg_le_neg h))

public lemma level_top {x : X} (h : shift 0 t ≤ x) : level x t = ⊤ :=
  edge_top (shift_le_iff.mp h)

public lemma level_bot {x : X} (h : x ≤ shift 0 b) (ht : b < t) : level x t = ⊥ := by
  refine bot_unique ((level_mono h t).trans ?_)
  unfold level
  rw [shift_shift, show b + -t = -(t-b) by ring]
  exact edge_ind_le ⊥ (sub_pos.mpr ht)

lemma level_arm (u : Lamp X) (hat : a < t) (htb : t ≤ b) :
    level (arm a b u) t = u := by
  have hab := sub_pos.mpr (hat.trans_le htb)
  have e : shift (arm a b u) (-t) =
      dilate (b-a) (shift u.val (-((t-a)/(b-a)))) := by
    unfold arm
    rw [shift_shift,dilate_shift _ hab.le,mul_neg,mul_div_cancel₀ _ hab.ne']
    congr 1
    ring
  unfold level
  rw [e,edge_dilate _ hab]
  exact edge_ind_eq u (div_pos (sub_pos.mpr hat) hab)
    ((div_le_one hab).mpr (by linarith))

public lemma cover (f : ℝ → Lamp X) (hf : Antitone f)
    (left : ∀ t u, (∀ s, s < t → u ≤ f s) → u ≤ f t)
    (hab : a < b) (ha : ∀ t, t ≤ a → f t = ⊤) (hb : ∀ t, b < t → f t = ⊥) :
    ∃ x : X, ∀ t, level x t = f t := by
  let S := (fun s => arm a s (f s)) '' Ioc a b
  have h : shift (0:X) b ∈ upperBounds S := by
    rintro _ ⟨s,hs,rfl⟩
    exact (arm_max _ hs.1.le).trans (shift_mono_right _ hs.2)
  have hn : arm a b (f b) ∈ S := ⟨b,⟨hab,le_rfl⟩,rfl⟩
  obtain ⟨x,hx⟩ := Ranked.exists_isLUB S ⟨_,hn⟩ ⟨_,h⟩
  have hax : shift 0 a ≤ x := (arm_min (f b)).trans (hx.1 hn)
  refine ⟨x, fun t => ?_⟩
  rcases le_or_gt t a with ht | ht
  · rw [ha t ht]
    exact level_top ((shift_mono_right _ ht).trans hax)
  rcases lt_or_ge b t with hbt | hbt
  · rw [hb t hbt]; exact level_bot (hx.2 h) hbt
  apply le_antisymm
  · refine left t _ fun s hst => ?_
    rcases le_or_gt s a with hs | hs
    · rw [ha s hs]; exact le_top
    have hu : x ≤ arm s b (f s) := by
      apply hx.2
      rintro _ ⟨r,hr,rfl⟩
      exact cross f hf hr ⟨hs.le,hst.trans_le hbt⟩
    exact (level_mono hu t).trans_eq (level_arm (f s) hst hbt)
  · have hl : arm a t (f t) ≤ x := hx.1 ⟨t,⟨ht,hbt⟩,rfl⟩
    exact (level_arm (f t) ht le_rfl).symm.le.trans (level_mono hl t)

public lemma level_left (x : X) (t) (u) (h : ∀ s, s < t → u ≤ level x s) :
    u ≤ level x t :=
  le_edge_limit
    (show Tendsto (fun s => shift x (-s)) (𝓝[<] t) (𝓝 (shift x (-t))) from
      ((BTMetric.continuous_shift.comp (continuous_const.prodMk continuous_neg)).tendsto t).mono_left
        nhdsWithin_le_nhds)
    (eventually_mem_nhdsWithin.mono h)

end OAI.NumberTheory.Langlands.Lamp
