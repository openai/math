module

public import OAI.NumberTheory.Langlands.PrismStrip
import OAI.NumberTheory.Langlands.BTBasic
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Reading aperture and crossings from charges

This file explains what information is carried by the prism "bill"
`bill F u`: length of intersection between the specialization of
a nonnegative bounded flag F and the long rectangle of a cut u.

* If this is full, specialization through t of level t>0 is contained
  in specialization of u; equivalently F crosses to u at every depth.
* By shifting scores this reads comparison `send F ≤ send G`.
* Uniform bounds (over window duration) on intersection excess can
  be read by scaling scores to steeper ramps.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Prism

open Filter Topology

variable {X : Type*} [Lattice X] [Ranked X] [BT X] {o : X}
    {L : Type*} [CompleteLattice L] [Ranked L]
    (R : Prism L o)

/-- For nonnegative bounded scores. -/
def bill (F : Score L) (u : L) : ℝ :=
  limUnder atTop fun H => rk (R.send F ⊓ R.strip 0 H u) - rk o

/-- Crossing into a fixed cut. -/
def Into (F : Score L) (u : L) : Prop :=
  ∀ t : ℝ, 0 < t → R.strip 0 t (F.ge t) ≤ R.strip 0 t u

/-- Comparison with another send, via crossings into strict levels. -/
lemma send_le_iff_into [CutOK L] [RankCC X] {F G : Score L}
    (hF : F.Bounded) (hG : G.Bounded) :
    R.send F ≤ R.send G ↔ ∀ s, R.Into (F.addConst (-s)) (G.gt s) := by
  rw [(R.sends_bounded hF).le_iff_cross (R.sends_bounded hG)]
  constructor
  · intro h s t ht
    rw [← shift_le_shift_iff (t := s), shift_strip, shift_strip, zero_add,
      Score.ge_addConst, sub_neg_eq_add]
    exact h _ _ (by linarith)
  · intro h s t ht
    have p := h s (t-s) (by linarith)
    rw [← shift_le_shift_iff (t := s), shift_strip, shift_strip, zero_add,
      Score.ge_addConst, sub_neg_eq_add, sub_add_cancel] at p
    exact p

variable {F : Score L} {H : ℝ}

omit [BT X] in
private lemma interval_mono {x y u v : X} (h : x ≤ y) (hle : u ≤ v) :
    rk (x ⊓ v) - rk (x ⊓ u) ≤ rk (y ⊓ v) - rk (y ⊓ u) := by
  simpa only [gap, inf_assoc, inf_eq_right.mpr hle] using
    gap_mono_left (inf_le_inf_right v h) u

private lemma rank_extend (u : L) {x : X} {s t : ℝ}
    (hs : 0 ≤ s) (hst : s ≤ t) (hx : x ≤ shift o s) :
    rk (x ⊓ R.strip 0 s u) = rk (x ⊓ R.strip 0 t u) := by
  rw [← R.inf_strip_right hs hst, inf_comm _ (shift o s), ← inf_assoc, inf_eq_left.mpr hx]

variable [CutOK L] [RankCC X]

lemma bill_eq (hH : 0 ≤ H) (hF : F.InRange 0 H) (u : L) :
    R.bill F u = rk (R.send F ⊓ R.strip 0 H u) - rk o := by
  refine Tendsto.limUnder_eq (tendsto_const_nhds.congr' ?_)
  have h := (R.sends_bounded hF.bounded).bounds hF
  filter_upwards [eventually_ge_atTop H] with t ht
  rw [R.rank_extend u hH ht h.2]

lemma bill_top_sub (hH : 0 ≤ H) (hF : F.InRange 0 H) (u : L) :
    R.bill F ⊤ - R.bill F u = gap (R.send F) (R.strip 0 H u) := by
  rw [R.bill_eq hH hF, R.bill_eq hH hF, sub_sub_sub_cancel_right, R.strip_top hH,
    inf_eq_left.mpr ((R.sends_bounded hF.bounded).bounds hF).2]
  rfl

lemma into_iff_send_le (_hH : 0 ≤ H) (hF : F.InRange 0 H) (u : L) :
    R.Into F u ↔ R.send F ≤ R.strip 0 H u := by
  have hs := R.sends_bounded hF.bounded
  have hub := hs 0
  rw [sup_eq_left.mpr (hs.bounds hF).1] at hub
  have zero := R.le_strip 0 H u
  constructor
  · intro hi
    apply hub.2
    rintro _ ⟨t,rfl⟩
    dsimp only
    rcases lt_or_ge 0 t with ht|ht
    · rcases lt_or_ge H t with h|h
      · rw [hF.ge_eq_bot h, R.strip_bot]
        exact zero
      exact (hi t ht).trans (R.strip_mono_right _ h _)
    · rw [R.strip_le_case ht]
      exact zero
  · intro he t ht
    have le : R.strip 0 t (F.ge t) ≤ R.strip 0 H u := (hub.1 (Set.mem_range_self t)).trans he
    rcases le_total t H with h|h
    · rw [← R.inf_strip_right ht.le h u]
      exact le_inf le (R.strip_le ht.le _)
    exact le.trans (R.strip_mono_right _ h _)

lemma into_iff_bill (hF : F.Bounded) (hn : 0 ≤ F) (u : L) :
    R.Into F u ↔ R.bill F u = R.bill F ⊤ := by
  obtain ⟨H,hH,h⟩ := hF.exists_inRange
  have hF' : F.InRange 0 H := ⟨hn,h.2⟩
  rw [eq_comm, ← sub_eq_zero, R.bill_top_sub hH hF', gap_eq_zero]
  exact R.into_iff_send_le hH hF' u

omit [RankCC X] in
lemma into_sup_zero_iff (u : L) :
    R.Into (F ⊔ 0) u ↔ R.Into F u := by
  unfold Into
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [Score.ge_sup, Score.zero_def, Score.ge_constant, ite_eq_right ht.not_ge, sup_bot_eq]

/-- A bill deficit controls the mismatch through any depth. -/
lemma gap_strip_le_bill (hF : F.Bounded) (hn : 0 ≤ F) (u : L)
    (t : ℝ) (ht : 0 ≤ t) :
    gap (R.strip 0 t (F.ge t)) (R.strip 0 t u) ≤ R.bill F ⊤ - R.bill F u := by
  obtain ⟨H,hH,h⟩ := hF.exists_inRange
  have hF' : F.InRange 0 (max H t) := (show F.InRange 0 H from ⟨hn,h.2⟩).mono
    le_rfl (le_max_left ..)
  rw [R.bill_top_sub (ht.trans (le_max_right ..)) hF', gap,
    R.rank_extend _ ht (le_max_right ..) (R.strip_le ht (F.ge t))]
  apply gap_mono_left
  have hs := R.sends_bounded hF
  have hs' := hs.strip_le 0 t
  rwa [sup_eq_left.mpr (hs.bounds hF').1] at hs'

/-- Bill deficit is bounded by the gap to any specialized flag supported in the cut. -/
lemma bill_sub_le_gap (hF : F.Bounded) (hn : 0 ≤ F) {G : Score L}
    (hG : G.Bounded) (hm : 0 ≤ G) (u : L) (hu : G.gt 0 ≤ u) :
    R.bill F ⊤ - R.bill F u ≤ gap (R.send F) (R.send G) := by
  obtain ⟨a,ha,hF⟩ := hF.exists_inRange
  obtain ⟨b,hb,hG⟩ := hG.exists_inRange
  have hH : 0 ≤ max a b := ha.trans (le_max_left ..)
  rw [R.bill_top_sub hH ⟨hn,(hF.mono le_rfl (le_max_left ..)).2⟩]
  apply gap_anti_right
  rw [← R.into_iff_send_le hH ⟨hm,(hG.mono le_rfl (le_max_right ..)).2⟩]
  exact fun t ht => R.strip_mono _ _ ((G.ge_le_gt ht).trans hu)

/-- Bound on all window intersection lengths relative to a baseline. -/
def BillBound (x u v : L) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t →
    rk (R.strip 0 t x ⊓ R.strip 0 t v) - rk (R.strip 0 t x ⊓ R.strip 0 t u) ≤ C

variable {R} {x u v : L} {C : ℝ}

lemma BillBound.bill_le (h : R.BillBound x u v C) (hle : u ≤ v)
    (hF : F.Bounded) (hn : 0 ≤ F) (hx : F.gt 0 ≤ x) :
    R.bill F v - R.bill F u ≤ C := by
  obtain ⟨H,hH,hF⟩ := hF.exists_inRange
  have hF' : F.InRange 0 H := ⟨hn,hF.2⟩
  rw [R.bill_eq hH hF', R.bill_eq hH hF', sub_sub_sub_cancel_right]
  refine (interval_mono ?_ (R.strip_mono _ _ hle)).trans (h H hH)
  rw [← R.into_iff_send_le hH hF']
  exact fun t ht => R.strip_mono _ _ ((F.ge_le_gt ht).trans hx)

lemma strip_diff_le_bill (hle : u ≤ v) (hF : F.Bounded) (hn : 0 ≤ F)
    (t : ℝ) (ht : 0 ≤ t) :
    rk (R.strip 0 t (F.ge t) ⊓ R.strip 0 t v) -
      rk (R.strip 0 t (F.ge t) ⊓ R.strip 0 t u) ≤
    R.bill F v - R.bill F u := by
  obtain ⟨a,ha,hf⟩ := hF.exists_inRange
  have hH : 0 ≤ max a t := ha.trans (le_max_left ..)
  have hF' : F.InRange 0 (max a t) := ⟨hn,(hf.mono le_rfl (le_max_left ..)).2⟩
  rw [R.bill_eq hH hF', R.bill_eq hH hF', sub_sub_sub_cancel_right,
    R.rank_extend v ht (le_max_right a t) (R.strip_le ht _),
    R.rank_extend u ht (le_max_right a t) (R.strip_le ht _)]
  apply interval_mono _ (R.strip_mono _ _ hle)
  have hs := R.sends_bounded hF
  have hs' := hs.strip_le 0 t
  rwa [sup_eq_left.mpr (hs.bounds hF').1] at hs'

section
variable (R)
omit [RankCC X] [CutOK L]

lemma gap_strip_le_mul {a b : ℝ} (h : a ≤ b) (u v : L) :
    gap (R.strip a b u) (R.strip a b v) ≤ (b-a) * gap u v := by
  rw [gap, gap]
  have hk := rk_mono (le_inf (R.strip_mono a b (inf_le_left (a := u) (b := v)))
    (R.strip_mono a b inf_le_right))
  rw [R.rk_strip h] at hk ⊢
  linarith

lemma strip_lipschitz [MetricSpace X] [MetricSpace L] [RankMetric X] [RankMetric L]
    {a b : ℝ} (h : a ≤ b) :
    LipschitzWith ⟨b-a, sub_nonneg.mpr h⟩ (R.strip a b) := by
  apply LipschitzWith.of_dist_le_mul
  intro u v
  rw [dist_eq_rdist, dist_eq_rdist, rdist, rdist, mul_add]
  exact add_le_add (R.gap_strip_le_mul h u v) (R.gap_strip_le_mul h v u)
end

open scoped RankMetric in
/-- An intersection bound through all durations is equivalent to
testing bills after positive dilations of any score with the right
strict support. -/
lemma billBound_iff (hle : u ≤ v) (hF : F.Bounded) (hn : 0 ≤ F) :
    R.BillBound (F.gt 0) u v C ↔
      ∀ a : ℝ, 0 < a → R.bill (F.scale a) v - R.bill (F.scale a) u ≤ C := by
  have nonneg (a : ℝ) : 0 ≤ F.scale a := by
    obtain ⟨b,_,h⟩ := hF.exists_inRange
    simpa only [mul_zero, Score.zero_def] using ((show F.InRange 0 b from ⟨hn,h.2⟩).scale' a).1
  constructor
  · intro h a ha
    apply h.bill_le hle (hF.scale a) (nonneg a)
    rw [F.gt_scale ha, zero_div]
  intro h t ht
  have d (a : ℝ) (ha : 0 < a) :=
    (strip_diff_le_bill hle (hF.scale a) (nonneg a) t ht).trans (h a ha)
  rcases ht.eq_or_lt with rfl|ht'
  · simpa only [strip_self] using d 1 one_pos
  let := Ranked.metricSpace L
  let := Ranked.metricSpace X
  have ts := ((R.strip_lipschitz ht).continuous.tendsto _).comp (F.tendsto_ge_right 0)
  have hk (x : L) :
      Tendsto (fun s => rk (R.strip 0 t (F.ge s) ⊓ R.strip 0 t x)) (𝓝[>] 0)
        (𝓝 (rk (R.strip 0 t (F.gt 0) ⊓ R.strip 0 t x))) :=
    (continuous_rk.tendsto _).comp (ts.inf_nhds tendsto_const_nhds)
  refine le_of_tendsto ((hk v).sub (hk u)) ?_
  filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
  have ha := div_pos ht' hs
  have h := d _ ha
  rwa [F.ge_scale ha, div_div_cancel₀ ht'.ne'] at h

variable (R)

/-- Crossing after adding a common cut to all positive levels. -/
def AlsoInto (x : L) (F : Score L) (u : L) : Prop :=
  ∀ t : ℝ, 0 < t → R.strip 0 t (x ⊔ F.ge t) ≤ R.strip 0 t u

open scoped RankMetric in
omit [RankCC X] in
/-- Boost a flag on a cut. -/
lemma alsoInto_iff (G : Score L) :
    R.AlsoInto (G.gt 0) F u ↔ ∀ a, 0 < a → R.Into (G.scale a ⊔ F) u := by
  unfold AlsoInto Into
  simp only [Score.ge_sup]
  constructor
  · intro h a ha t ht
    rw [G.ge_scale ha]
    refine (R.strip_mono _ _ (sup_le_sup ?_ le_rfl)).trans (h t ht)
    exact G.ge_le_gt (div_pos ht ha)
  · intro h t ht
    let := Ranked.metricSpace L
    let := Ranked.metricSpace X
    have hs : Tendsto (fun s => R.strip 0 t (G.ge s ⊔ F.ge t)) (𝓝[>] 0)
        (𝓝 (R.strip 0 t (G.gt 0 ⊔ F.ge t))) :=
      ((R.strip_lipschitz ht.le).continuous.tendsto _).comp
        ((G.tendsto_ge_right 0).sup_nhds tendsto_const_nhds)
    refine le_of_tendsto hs ?_
    filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
    have q := h _ (div_pos ht hs) t ht
    rwa [G.ge_scale (div_pos ht hs), div_div_cancel₀ ht.ne'] at q

/-- Intersection excess bound above a common cut, through every duration. -/
def CrossBound (b x y : L) (C : ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → rk (R.strip 0 t x ⊓ R.strip 0 t y) ≤ rk o + t * rk b + C

omit [RankCC X] [CutOK L] in
lemma crossBound_iff {b : L} (hx : b ≤ x) :
    R.CrossBound b x v C ↔ R.BillBound x b v C := by
  unfold CrossBound BillBound
  refine forall_congr' fun t => forall_congr' fun ht => ?_
  rw [inf_eq_right.mpr (R.strip_mono _ _ hx), sub_le_iff_le_add', R.rk_strip ht b,
    sub_zero, shift_zero]

omit [RankCC X] in
lemma crossBound_bot_iff :
    R.CrossBound ⊥ x v 0 ↔ ∀ t, 0 ≤ t → R.strip 0 t x ⊓ R.strip 0 t v = o := by
  simp only [CrossBound, rk_bot, mul_zero, add_zero]
  refine forall_congr' fun t => forall_congr' fun ht => ⟨fun h => ?_, fun h => rk_mono h.le⟩
  exact (eq_of_le_of_rk_ge (by
    simpa only [shift_zero] using le_inf (R.le_strip 0 t x) (R.le_strip 0 t v)) h).symm

end OAI.NumberTheory.Langlands.Prism
