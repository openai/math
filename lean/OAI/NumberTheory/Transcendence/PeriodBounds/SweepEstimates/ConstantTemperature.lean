module

public import Mathlib.Order.Filter.AtTopBot.Interval
public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.SweepEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Step.CropCross
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws.Ambient

/-!
# Sweeping ruler: temperature flat

*Arithmetic estimates* L13449–55. Splice via StateSpace.Step.Crop.Cross. Readout via pairing.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT Filter Topology

theorem smaller {J : Region} (h : 1 < J.len) :
    (J.low (J.lo+1)).len < J.len ∧ (J.high (J.lo+1)).len < J.len := by
  simp only [Region.len, Region.low_hi, Region.low_lo, Region.high_hi, Region.high_lo] at *
  omega

theorem cut (J : Region) (c : ℤ) :
    (strip J).Parts (strip (J.low c)) (strip (J.high c)) :=
  fun _ => J.cut c

variable [Digit] (A : Arena)

def hue (J : Region) (f : Trace) : A (Labels (strip J)) :=
  if _h : 1 < J.len then
    (cut J (J.lo+1)).splice (hue (J.low (J.lo+1)) f) (hue (J.high (J.lo+1)) f)
  else
    A.anchor _ (f J.lo)
termination_by J.len
decreasing_by
  · exact (smaller _h).1
  · exact (smaller _h).2

private theorem empty {J : Region} (h : J.len = 0) (x y : A (Labels (strip J))) : x = y :=
  ((show (strip J).Vacant from fun _ => h).states).allEq x y

theorem hue_splice {J K L : Region}
    (p : (strip J).Parts (strip K) (strip L)) (f : Trace) :
    hue A J f = p.splice (hue A K f) (hue A L f) := by
  induction J using (measure Region.len).wf.induction generalizing K L with
  | h J ih =>
    have q : J.Parts K L := p ((), false)
    have len := q.1
    by_cases j : J.len = 0
    · exact empty A j _ _
    by_cases k : K.len = 0
    · obtain rfl := q.eq_right k (by omega)
      rw [p.splice_right]
    by_cases l : L.len = 0
    · obtain rfl := q.eq_left (by omega) l
      rw [p.splice_left]
    have h : 1 < J.len := by omega
    let c := J.lo + 1
    obtain ⟨ql, qh⟩ := q.cuts c
    rw [ih K (show K.len < J.len by omega) (cut K c),
        ih L (show L.len < J.len by omega) (cut L c)]
    rw [hue, dite_eq_left h,
        ih (J.low c) (smaller h).1 (K := K.low c) (L := L.low c) (fun _ => ql),
        ih (J.high c) (smaller h).2 (K := K.high c) (L := L.high c) (fun _ => qh)]
    exact (p.splice_cut (fun _ => c) _ _ _ _).symm

omit [Digit] in
private theorem subdivide {P : Region → Prop} (J : Region)
    (empty : ∀ J, J.len = 0 → P J)
    (unit : ∀ J, J.len = 1 → J.lo ∈ Set.Ico J.lo J.hi → P J)
    (split : ∀ J c, P (J.low c) → P (J.high c) → P J) :
    P J := by
  induction J using (measure Region.len).wf.induction with
  | h J ih =>
    rcases lt_trichotomy J.len 1 with h|h|h
    · exact empty J (by omega)
    · exact unit J h ⟨le_rfl, by have := J.len_int; omega⟩
    · exact split _ _ (ih _ (smaller h).1) (ih _ (smaller h).2)

private theorem hue_unit {J : Region} (h : J.len = 1) (f : Trace) :
    hue A J f = A.anchor _ (f J.lo) := by
  rw [hue, dite_eq_right (by omega)]

omit [Digit] in
private theorem thin {J K : Region} {p : ℤ → Prop}
    (h : ∀ j ∈ Set.Ico J.lo J.hi, p j) (k : K ≤ J) (j : ℤ)
    (hj : j ∈ Set.Ico K.lo K.hi) :
    p j := h _ ⟨k.1.trans hj.1, hj.2.trans_le k.2⟩

theorem hue_central (J : Region) (f : Trace) (s : ℝ)
    (h : ∀ j ∈ Set.Ico J.lo J.hi, f j = s) :
    hue A J f = A.anchor _ s := by
  induction J using subdivide with
  | empty J e => exact empty A e _ _
  | unit J one i => rw [hue_unit A one, h _ i]
  | split J c l r =>
    rw [hue_splice A (cut J c),
      l (thin h (J.low_le c)), r (thin h (J.high_le c)),
      DigitBand.Parts.splice_anchor]

theorem hue_shift (J : Region) (f g : Trace) (c : ℝ)
    (h : ∀ j ∈ Set.Ico J.lo J.hi, g j = f j + c) :
    hue A J g = A.shift (hue A J f) c := by
  induction J using subdivide with
  | empty J e => exact empty A e _ _
  | unit J one i => rw [hue_unit A one, hue_unit A one, h _ i, Arena.shift_anchor]
  | split J d l r =>
    rw [hue_splice A (cut J d) g, hue_splice A (cut J d) f,
      l (thin h (J.low_le d)), r (thin h (J.high_le d))]
    -- as StateSpace.Step.Slice.Rebase (inline simp here to keep deps small)
    rw [DigitBand.Parts.splice, DigitBand.Parts.splice, ← Arena.run_shift, Arena.shift_pack]

abbrev weight : ℝ := 2 * Real.log Digit.val

private theorem splice_sq {ι : Type} {B K L : DigitBand ι} (p : B.Parts K L)
    (x x' : A (Labels K)) (y y' : A (Labels L)) :
    dist (p.splice x y) (p.splice x' y') ^ 2 =
      dist x x' ^ 2 + dist y y' ^ 2 := by
  rw [DigitBand.Parts.splice, DigitBand.Parts.splice, dist_run, sq_pack]

theorem hue_sq (J : Region) (f g : Trace) :
    dist (hue A J f) (hue A J g) ^ 2 =
      weight * ∑ i ∈ Finset.Ico J.lo J.hi, (f i - g i) ^ 2 := by
  induction J using subdivide with
  | empty J e =>
    rw [empty A e (hue A J f) (hue A J g), J.len_zero.mp e]
    simp
  | unit J one _ =>
    have seg : Finset.Ico J.lo J.hi = {J.lo} := by
      ext
      rw [Finset.mem_Ico, Finset.mem_singleton]
      have := J.len_int
      omega
    rw [seg, Finset.sum_singleton, hue_unit A one, hue_unit A one, Arena.dist_anchor,
      mul_pow, Real.dist_eq, sq_abs, Real.sq_sqrt (width_nonneg _), width_all,
      show Nat.card TwoWire = 2 by simp [TwoWire, Nat.card_eq_fintype_card], one]
    simp only [weight]
    push_cast
    ring
  | split J d l r =>
    rw [hue_splice A (cut J d) f, hue_splice A (cut J d) g, splice_sq, l, r,
      show (J.high d).lo = (J.low d).hi from rfl,
      ← mul_add, ← Finset.sum_union (Finset.Ico_disjoint_Ico_consecutive ..),
      Finset.Ico_union_Ico_eq_Ico (J.low d).le (J.high d).le]
    rfl

theorem log_pos : 0 < Real.log Digit.val :=
  Real.log_pos (by exact_mod_cast Digit.prime.one_lt)

theorem weight_pos : 0 < weight := mul_pos (by norm_num) log_pos

theorem hue_between {J K : Region} (h : strip J ≤ strip K) (f : Trace) :
    hue A K f =
      ((strip K).cut (strip J).lo).splice
        (hue A (K.low J.lo) f)
        ((DigitBand.finish h).splice (hue A J f) (hue A (K.high J.hi) f)) := by
  rw [hue_splice A (cut K J.lo)]
  have p : (strip (K.high J.lo)).Parts (strip J) (strip (K.high J.hi)) := DigitBand.finish h
  rw [hue_splice A p]
  rfl

theorem crop_hue [Arena.Facts] {J K : Region} (h : strip J ≤ strip K) (f : Trace) :
    DigitBand.crop h (hue A K f) = hue A J f := by
  erw [hue_between A h f, DigitBand.crop, DigitBand.Parts.k_splice, DigitBand.Parts.q_splice]

theorem hue_pair (t : Therm) {J K : Region} (h : strip J ≤ strip K) (f : Trace)
    (x y : A (Labels (strip J))) :
    dist (hue A K f) (DigitBand.grow t h x) ^ 2 - dist (hue A K f) (DigitBand.grow t h y) ^ 2 =
      dist (hue A J f) x ^ 2 - dist (hue A J f) y ^ 2 := by
  rw [hue_between A h f]
  unfold DigitBand.grow
  erw [splice_sq, splice_sq, splice_sq, splice_sq]
  ring

def notch (s : ℝ) : ℤ := ⌈s / Real.log Digit.val⌉

@[simp] theorem notch_zero : notch 0 = 0 := by simp [notch]

theorem notch_le {s : ℝ} {j : ℤ} : notch s ≤ j ↔ s ≤ line j :=
  Int.ceil_le.trans (div_le_iff₀ log_pos)

theorem switch_at (t : Therm) (s : ℝ) (j : ℤ) :
    switch t s j = if notch s ≤ j then t.u else t.l := by simp only [switch, notch_le]

theorem squareSum_switch (t : Therm) (s : ℝ) :
    squareSum t (switch t s) := by
  apply summable_of_ne_finset_zero (s := Finset.Ico (min 0 (notch s)) (max 0 (notch s)))
  intro j hj
  rw [Finset.mem_Ico] at hj
  have iff : notch s ≤ j ↔ notch 0 ≤ j := by rw [notch_zero]; omega
  rw [switch_at, switch_at]
  simp [iff]

theorem hue_switch (t : Therm) (s : ℝ) (J : Region) :
    hue A J (switch t s) = (strip J).step A t (notch s) := by
  let c := notch s
  rw [hue_splice A (cut J c),
      hue_central A (J.low c) (switch t s) t.l (by
        intro j hj
        simp only [Set.mem_Ico, Region.low_lo, Region.low_hi] at hj
        rw [switch_at, ite_eq_right (by omega)]),
      hue_central A (J.high c) (switch t s) t.u (by
        intro j hj
        simp only [Set.mem_Ico, Region.high_lo, Region.high_hi] at hj
        rw [switch_at, ite_eq_left (by omega)])]
  rfl

variable {t : Therm} {f g : Trace}

theorem squareSum.pair (hf : squareSum t f) (hg : squareSum t g) :
    Summable (fun j => (f j - g j)^2) := by
  unfold squareSum at *
  refine Summable.of_nonneg_of_le (fun _ => sq_nonneg _) ?_ ((hf.add hg).mul_left 2)
  intro i
  nlinarith [sq_nonneg ((f i - switch t 0 i) + (g i - switch t 0 i))]

/-! ### Passage to the ambient pad -/

open AmbientSpace Region

def daub (t : Therm) (f : Trace) (n : ℕ) : AmbientSpace A t TwoWire :=
  embed t (hue A (radius n) f)

def paint (t : Therm) (f : Trace) : AmbientSpace A t TwoWire :=
  limUnder atTop (daub A t f)

variable [AmbientFacts] [A.FlagInterpolation] [A.Fold]

private theorem daub_pair (t : Therm) (f : Trace) {J : Region} {n : ℕ} (h : J ≤ radius n)
    (x y : A (Labels (strip J))) :
    dist (daub A t f n) (embed t x) ^ 2 - dist (daub A t f n) (embed t y) ^ 2 =
      dist (hue A J f) x ^ 2 - dist (hue A J f) y ^ 2 := by
  have h' : strip J ≤ strip (radius n) := fun _ => h
  rw [daub, ← embed_grow h' x, ← embed_grow h' y,
    (isometry_embed _).dist_eq, (isometry_embed _).dist_eq, hue_pair]

private theorem daub_switch (t : Therm) (n : ℕ) :
    daub A t (switch t 0) n = step A t TwoWire 0 := by
  rw [daub, hue_switch, notch_zero]
  exact (steps_embed _ (B := strip (radius n))
    (fun _ => show -(n:ℤ) ≤ 0 by omega)
    (fun _ => show 0 ≤ (n:ℤ) by omega)).symm

private theorem daub_limit (hf : squareSum t f) (hg : squareSum t g) :
    Tendsto (fun n => dist (daub A t f n) (daub A t g n) ^ 2)
      atTop (𝓝 (weight * ∑' i, (f i - g i) ^ 2)) := by
  simp only [daub, (isometry_embed _).dist_eq, hue_sq]
  exact (Tendsto.comp (hf.pair hg).hasSum Finset.tendsto_Ico_neg).const_mul _

private theorem daub_cauchy (hf : squareSum t f) :
    CauchySeq (daub A t f) := by
  rw [Metric.cauchySeq_iff']
  intro ε e
  obtain ⟨m, hm⟩ := Metric.cauchySeq_iff'.mp
    (daub_limit A hf (squareSum_switch t 0)).cauchySeq _ (pow_pos e 2)
  refine ⟨m, fun n hn => (sq_lt_sq₀ dist_nonneg e.le).mp ?_⟩
  have d := (Real.dist_eq _ _ ▸ hm n hn)
  apply lt_of_eq_of_lt _ (lt_of_le_of_lt (le_abs_self _) d)
  rw [daub_switch A t n, ← daub_switch A t m]
  have z : ∀ x, daub A t x m = embed t (hue A (radius m) x) := fun _ => rfl
  rw [z f, z (switch t 0), (isometry_embed _).dist_eq]
  rw [eq_sub_iff_add_eq', ← eq_sub_iff_add_eq, daub_pair A t f ((radius_le ..).mpr hn),
    dist_self, zero_pow (by decide), sub_zero]

theorem daub_tendsto (hf : squareSum t f) :
    Tendsto (daub A t f) atTop (𝓝 (paint A t f)) :=
  tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (daub_cauchy A hf))

theorem paint_lives (hf : squareSum t f) :
    (paint A t f).Lives :=
  body_ambient.closed.mem_of_tendsto (daub_tendsto A hf)
    (Eventually.of_forall fun _ => embed_lives _)

theorem paint_coords [Arena.Facts] (hf : squareSum t f) (J : Region) :
    (paint A t f).restrict (strip J) = hue A J f := by
  rw [← dist_le_zero]
  apply ge_of_tendsto ((tendsto_iff_dist_tendsto_zero.mp (daub_tendsto A hf)))
  filter_upwards [J.eventually_radius] with n hn
  have h' : strip J ≤ strip (radius n) := fun _ => hn
  rw [dist_comm, ← crop_hue A h', ← restrict_le_embed (t := t)]
  exact dist_restrict _ (embed_lives _) (paint_lives A hf)

theorem paint_sq (hf : squareSum t f) (hg : squareSum t g) :
    dist (paint A t f) (paint A t g) ^ 2 =
      weight * ∑' i, (f i - g i) ^ 2 :=
  tendsto_nhds_unique
    (((daub_tendsto A hf).dist (daub_tendsto A hg)).pow 2)
    (daub_limit A hf hg)

theorem paint_switch (t : Therm) (s : ℝ) :
    paint A t (switch t s) = step A t TwoWire (notch s) := by
  refine tendsto_nhds_unique (daub_tendsto A (squareSum_switch t s))
    (((tendsto_restrict (step_lives (notch s))).comp tendsto_radial).congr ?_)
  intro n
  rw [Function.comp_apply, restrict_step, daub, hue_switch]
  rfl

theorem paint_pair (hf : squareSum t f) (J : Region) (x y : A (Labels (strip J))) :
    dist (paint A t f) (embed t x) ^ 2 - dist (paint A t f) (embed t y) ^ 2 =
      dist (hue A J f) x ^ 2 - dist (hue A J f) y ^ 2 := by
  refine tendsto_nhds_unique
    ((((daub_tendsto A hf).dist tendsto_const_nhds).pow 2).sub
      (((daub_tendsto A hf).dist tendsto_const_nhds).pow 2))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [J.eventually_radius] with n hn using (daub_pair A t f hn x y).symm

def paletteMap (t : Therm) : StripMap A t := ⟨hue A, paint A t⟩

theorem readout (hf : squareSum t f) (hg : squareSum t g)
    (J : Region) (x y : A (Labels (strip J))) (c : ℝ)
    (h : ∀ j ∈ Set.Ico J.lo J.hi, g j = f j + c) :
    cross (paint A t f) (paint A t g) (embed t y) (embed t x) =
      c * (A.length x - A.length y) := by
  have hf' := paint_pair A hf J x y
  have hg' := paint_pair A hg J y x
  rw [hue_shift A J _ _ _ h, Arena.dist_shift_sq, Arena.dist_shift_sq] at hg'
  unfold cross
  linear_combination hf' / 2 + hg' / 2

theorem palette [Arena.Facts] (t : Therm) : Palette (paletteMap A t) where
  chart := ⟨hue_central A, hue_splice A⟩
  switch := squareSum_switch t
  lives hf := paint_lives A hf
  coords hf := paint_coords A hf
  convergent hf hg := hf.pair hg
  metric hf hg := paint_sq A hf hg
  readout hf hg := readout A hf hg

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.MeshScale
