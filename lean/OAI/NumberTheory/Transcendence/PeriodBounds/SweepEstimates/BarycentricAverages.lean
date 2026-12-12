module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates.Clamping
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Laws

/-!
# Rolling

Dilation-interval barycenters (§G.4, also §G.5) and proof of GateClaim.
See also the SweepEstimates notes (*Arithmetic estimates*).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates

open Filter Topology MeasureTheory OAI.NumberTheory.Transcendence.Schanuel.CAT

/-- Lebesgue on the parameter interval for `pane`. -/
def dew : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure dew where
  measure_univ := by simp [dew]

theorem dew_ae : ∀ᵐ s ∂dew, s ∈ Set.Ioc (0 : ℝ) 1 :=
  ae_restrict_mem measurableSet_Ioc

section

variable [Digit] [StateLaws]
variable {A : Arena} [A.FlagInterpolation] [A.Fold] {t : Therm}
variable (k C : ℝ) (x : ComplexState A t Unit)

theorem continuous_pane : Continuous (pane k C x) := by
  have h : Continuous (fun s => ((C+s)*k, x)) := by fun_prop
  unfold pane
  have hh := StateSpace.continuous_dial.comp' h
  exact hh

theorem pane_moment (y : ComplexState A t Unit) :
    Integrable (fun s => dist (pane k C x s) y ^ 2) dew :=
  (((continuous_pane ..).dist continuous_const).pow 2).integrableOn_Ioc

theorem pane_isL1 : SurfaceEnergy.IsL1 dew (pane k C x) :=
  ⟨(continuous_pane ..).aestronglyMeasurable, fun _ =>
    ((continuous_pane ..).dist continuous_const).integrableOn_Ioc⟩

private theorem average_iff_bary (y : ComplexState A t Unit) :
    Average (pane k C x) y ↔ y = SurfaceEnergy.bary dew (pane k C x) := by
  constructor
  · intro h
    refine (pane_isL1 ..).eq_bary (fun z => ?_)
    rw [integral_sub (pane_moment ..) (pane_moment ..)]
    exact sub_nonneg.mpr (h z)
  · rintro rfl z
    have h := (pane_isL1 k C x).variance z
    rw [integral_sub (pane_moment ..) (pane_moment ..)] at h
    exact sub_nonneg.mp ((sq_nonneg _).trans h)

theorem roll_eq_bary : roll k C x = SurfaceEnergy.bary dew (pane k C x) :=
  (average_iff_bary ..).mp (Classical.epsilon_spec ⟨_, (average_iff_bary ..).mpr rfl⟩)

theorem roll_dial (D : ℝ) :
    (roll k C x).dial ((D-C) * k) = roll k D x := by
  have he : StateSpace.dial ((D-C) * k) ∘ pane k C x = pane k D x := by
    funext s
    rw [Function.comp_apply, pane, pane, ← StateSpace.dial_add]
    ring_nf
  rw [roll_eq_bary, roll_eq_bary,
    (pane_isL1 ..).isometry_bary (StateSpace.isometry_dial _), he]

/-- Variance bound, translating the interval integral to [C,C+1],
taking integrand at 0-based pane. -/
private theorem roll_variance (y : ComplexState A t Unit) :
    dist (roll k C x) y ^ 2 ≤ ∫ s in C..C+1,
      dist (pane k 0 x s) y ^ 2 - dist (pane k 0 x s) (roll k C x) ^ 2 := by
  have h := (pane_isL1 k C x).variance y
  rw [← roll_eq_bary] at h
  let f s := dist (pane k 0 x s) y ^ 2 - dist (pane k 0 x s) (roll k C x) ^ 2
  have he := intervalIntegral.integral_comp_add_left (a := 0) (b := 1) f C
  rw [add_zero] at he
  change _ ≤ ∫ s in C..C+1, f s
  rw [← he, intervalIntegral.integral_of_le zero_le_one]
  simpa only [f, pane, dew, zero_add] using h

omit [Digit] [StateLaws] in
open intervalIntegral in
private theorem slide {C D K : ℝ} (h : C ≤ D) {f : ℝ → ℝ}
    (cf : Continuous f) (hf : ∀ s, f s - f (s+1) ≤ K) :
    (∫ s in C..C+1, f s) - (∫ s in D..D+1, f s) ≤ (D - C) * K := by
  have cf' : Continuous (fun s => f (s+1)) := by fun_prop
  have g := integral_mono (μ := volume) h ((cf.sub cf').intervalIntegrable ..)
    intervalIntegrable_const hf
  simp only [Pi.sub_apply] at g
  rw [integral_sub (cf.intervalIntegrable ..) (cf'.intervalIntegrable ..),
    integral_comp_add_right, intervalIntegral.integral_const, smul_eq_mul] at g
  rw [integral_interval_sub_interval_comm (cf.intervalIntegrable ..)
    (cf.intervalIntegrable ..) (cf.intervalIntegrable ..)]
  exact g

/-- Contraction comparing two rolling averages by sliding one
parameter interval over the other. -/
private theorem roll_slide {C D : ℝ} (h : C ≤ D) :
    dist (roll k C x) (roll k D x) ≤ (D - C) * dist x (x.dial k) := by
  let a := roll k C x
  let b := roll k D x
  let w := pane k 0 x
  let f s := dist (w s) b ^ 2 - dist (w s) a ^ 2
  have cw : Continuous w := continuous_pane ..
  have cf : Continuous f := by unfold f; fun_prop
  have step (s) : f s - f (s+1) ≤ 2 * dist x (x.dial k) * dist a b := by
    have he : dist (w s) (w (s+1)) = dist x (x.dial k) := by
      unfold w pane
      rw [zero_add, zero_add, add_mul, one_mul, StateSpace.dial_add, (StateSpace.isometry_dial _).dist_eq]
    have g := cross_le (w s) (w (s+1)) a b
    rw [cross, he] at g
    unfold f
    linear_combination 2 * g
  have ha : dist a b ^ 2 ≤ ∫ s in C..C+1, f s := roll_variance ..
  have hb : dist a b ^ 2 ≤ -(∫ s in D..D+1, f s) := by
    rw [dist_comm a, ← intervalIntegral.integral_neg]
    simp only [f, neg_sub]
    exact roll_variance ..
  change dist a b ≤ _
  rcases (show 0 ≤ dist a b from dist_nonneg).eq_or_lt with e | e
  · rw [← e]
    exact mul_nonneg (sub_nonneg.mpr h) dist_nonneg
  apply le_of_mul_le_mul_right _ e
  linear_combination ha / 2 + hb / 2 + slide h cf step / 2

variable {k C x}

/-- Rolling over an interval of length k gives an especially slow node. -/
theorem roll_slow (hx : x.Maxwell) (hl : x.Localized)
    (hk : 0 < k) (s v : ℝ) :
    dist ((roll k C x).dial s) ((roll k C x).dial v) ≤
      32 * t.width / Real.sqrt k * |s - v| := by
  wlog h : s ≤ v generalizing s v
  · rw [dist_comm, abs_sub_comm]
    exact this v s (le_of_not_ge h)
  have shift (w : ℝ) : (roll k C x).dial w = roll k (C+w/k) x := by
    have h := roll_dial k C x (C+w/k)
    rwa [add_sub_cancel_left, div_mul_cancel₀ _ hk.ne'] at h
  have cap : dist x (x.dial k) ≤ 32 * t.width * Real.sqrt k := by
    have g := StateSpace.RMaxwell.dist_dial hx.real hl k
    rw [abs_of_pos hk, Nat.card_prod] at g
    apply g.trans
    have := t.width_nonneg
    have : Real.sqrt (Nat.card Unit * Nat.card Bool : ℕ) ≤ 2 := by
      norm_num
    linear_combination 16 * t.width * min k (Real.sqrt k) * this +
      32 * t.width * min_le_right k (Real.sqrt k)
  rw [shift, shift, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
  have h' : C + s/k ≤ C + v/k := by gcongr
  refine (roll_slide k x h').trans ?_
  apply (mul_le_mul_of_nonneg_left cap (sub_nonneg.mpr h')).trans
  rw [add_sub_add_left_eq_sub, ← sub_div]
  apply le_of_eq
  field_simp
  rw [Real.sq_sqrt hk.le]
  ring

theorem roll_maxwell (hx : x.Maxwell) : (roll k C x).Maxwell := by
  rw [roll_eq_bary]
  exact (pane_isL1 ..).bary_mem StateSpace.isClosed_Maxwell StateSpace.geoconvex_Maxwell
    (.of_forall fun _ => hx.dial _)

/-- Uniform preservation of localization. -/
theorem roll_close (b : Bond) (C : ℝ) (t : Therm) :
    ∃ d : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {x : ComplexState A t Unit}
      {k : ℝ}, 1 ≤ k → x.Close b k →
      (roll k C x).Close d k ∧
      Integrable (fun s => (pane k C x s).length) dew ∧
      (roll k C x).length = ∫ s, (pane k C x s).length ∂dew := by
  obtain ⟨d, hd⟩ := StateSpace.dial_close (ι := Unit × Bool) t.width b (|C| + 1)
  use d
  intro A _ _ x k hk hx
  rw [roll_eq_bary]
  apply StateSpace.length_bary (pane_isL1 ..)
  filter_upwards [dew_ae] with s hs
  apply hd le_rfl hx
  rw [abs_mul, abs_of_pos (one_pos.trans_le hk), max_eq_right hk]
  gcongr
  exact (abs_add_le ..).trans (by rw [abs_of_pos hs.1]; gcongr; exact hs.2)

section

omit [StateLaws] [A.FlagInterpolation] [A.Fold]
variable {ι : Type} [Finite ι] {u : StateSpace A t ι} {a b : Bond}

theorem relax (h : u.Close a k) (hab : a ≤ b) : u.Close b k := by
  intro n hn
  obtain ⟨y, hy, hd⟩ := h n (hn.faster hab.1)
  exact ⟨y, hy, hd.trans (hab.2 n)⟩

theorem amplify (h : u.Close a k) {s : ℝ} (hs : k ≤ s) : u.Close a s :=
  fun n hn => h n (hn.smaller hs)

theorem tame (h : u.Close a k) : u.Localized := by
  obtain ⟨n, hn⟩ := (a.ready_eventually k).exists
  exact ⟨{ a with delay := n }, fun m hm => h m (hn.later hm.waited)⟩

end

theorem roll_length_diff {y : ComplexState A t Unit}
    {a b : Bond} (hx : x.Close a k) (hy : y.Close b k) (hk : 1 ≤ k) :
    (roll k C x).length - (roll k C y).length = x.length - y.length := by
  obtain ⟨_, hx'⟩ := roll_close a C t
  obtain ⟨_, hy'⟩ := roll_close b C t
  obtain ⟨_, hix, ex⟩ := hx' hk hx
  obtain ⟨_, hiy, ey⟩ := hy' hk hy
  rw [ex, ey, ← integral_sub hix hiy]
  simp only [pane, StateSpace.length_dial _ (tame hx), StateSpace.length_dial _ (tame hy),
    sub_sub_sub_cancel_right, integral_const, probReal_univ, one_smul]

theorem lantern_maxwell : (lantern A t).Maxwell :=
  StateSpace.RMaxwell.toComplex StateSpace.rmaxwell_marker

theorem lantern_close (t : Therm) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold],
      (lantern A t).Close b 1 := by
  obtain ⟨a, _, h⟩ := StateSpace.marker_bounds t.width
  refine ⟨a.fan Bool, ?_⟩
  intro A _ _
  unfold lantern StateSpace.toComplex StateSpace.power
  exact StateSpace.close_reindex (StateSpace.close_pile fun _ => (h le_rfl).1) _

theorem stop_close (C : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold],
      ∀ {k : ℝ}, 1 ≤ k → (stop A k C).Close b k := by
  obtain ⟨a, ha⟩ := lantern_close Therm.unit
  obtain ⟨b, hb⟩ := roll_close a C Therm.unit
  use b
  intro A _ _ k hk
  exact (hb hk (amplify ha hk)).1

theorem stop_maxwell : (stop A k C).Maxwell :=
  roll_maxwell lantern_maxwell

theorem clamp_maxwell {y : Pod A} (hy : y.Maxwell) : (clamp k C y).Maxwell :=
  StateSpace.Maxwell.lowOut (StateSpace.Maxwell.highOut hy stop_maxwell) stop_maxwell

theorem Clamped.maxwell {y : Pod A} (hy : Clamped k C y) : y.Maxwell := by
  obtain ⟨x, hx, rfl⟩ := hy
  exact clamp_maxwell hx

theorem defect_self {y : Pod A} (hy : y.Maxwell) (hl : y.Localized)
    {s : ℝ} (hs : 0 ≤ s) : y.Ds s y ≤ 1 := by
  refine (StateSpace.Ds_anti le_rfl hs _ _).trans ?_
  apply (ENNReal.toReal_le_toReal (StateSpace.Ds_lt_top le_rfl hl hl).ne (by simp)).mp
  change (y.D y).toReal ≤ _
  rw [StateSpace.RMaxwell.D_self hy.real hl, Therm.width_unit, Nat.card_prod]
  have h := Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)
  norm_num
  linarith only [h]

theorem defect_stop (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) :
    (stop A k C).Ds s (stop A k C) ≤ 1 := by
  obtain ⟨_, hc⟩ := stop_close C
  exact defect_self stop_maxwell (tame (hc hk)) hs

theorem defect_clamp (hk : 1 ≤ k) {s : ℝ} (hs : 0 ≤ s) (x y : Pod A) :
    (clamp k C x).Ds s (clamp k C y) ≤ x.Ds s y + 2 := by
  unfold clamp
  rw [show (2 : ENNReal) = 1 + 1 by norm_num, ← add_assoc]
  refine le_trans (le_self_add.trans (StateSpace.Ds_out hs ..)) ?_
  exact add_le_add (le_add_self.trans ((StateSpace.Ds_out hs ..).trans
    (add_le_add le_rfl (defect_stop hk hs)))) (defect_stop hk hs)

theorem dist_clamp (x y : Pod A) : dist (clamp k C x) (clamp k C y) ≤ dist x y := by
  have h (a b z : Pod A) := StateSpace.sq_out a z b z
  simp only [dist_self, zero_pow (by decide : 2 ≠ 0), add_zero] at h
  unfold clamp
  refine le_of_sq_le_sq ?_ dist_nonneg
  exact ((le_add_of_nonneg_right (sq_nonneg _)).trans (h ..)).trans
    ((le_add_of_nonneg_left (sq_nonneg _)).trans (h ..))

end

theorem barycentricAverages_holds : StateLaws → GateClaim := by
  intro _ _ C
  obtain ⟨a, ha⟩ := stop_close C
  obtain ⟨b, hb⟩ := stop_close (mirror C)
  obtain ⟨d, hd⟩ := StateSpace.clamp_bounds (ι := Unit × Bool) Therm.unit.width (a+b)
  use a+d
  intro A _ _ k hk
  refine {
    integrable := pane_moment _ _ _
    average := fun x => ?_
    node := stop_maxwell
    close := relax (ha hk) (a.add_left d)
    slow := ?_
    clamp_node := Clamped.maxwell
    clamp_close := fun x => relax (hd le_rfl x (relax (ha hk) (a.add_left b))
      (relax (hb hk) (a.add_right b))).1 (a.add_right d)
    nonexpanding := dist_clamp
    defect := defect_clamp hk
  }
  · rw [average_iff_bary, stop, roll_eq_bary]
  · intro s v
    obtain ⟨_, h⟩ := lantern_close Therm.unit
    unfold stop
    simpa only [Therm.width_unit, mul_one] using
      roll_slow (C := C) (x := lantern A Therm.unit) lantern_maxwell (tame h)
        (one_pos.trans_le hk) s v

variable [Digit] [StateLaws] {k C : ℝ} {A : Arena} [A.FlagInterpolation] [A.Fold]

theorem clamp_close (C : ℝ) :
    ∃ b : Bond, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {k : ℝ}, 1 ≤ k →
      ∀ x : Pod A, (clamp k C x).Close b k := by
  obtain ⟨b, h⟩ := barycentricAverages_holds ‹_› C
  use b
  intro A _ _ k hk
  exact (h k hk).clamp_close

theorem Clamped.localized {y : Pod A} (hy : Clamped k C y) (hk : 1 ≤ k) :
    y.Localized := by
  obtain ⟨x, _, rfl⟩ := hy
  obtain ⟨_, h⟩ := clamp_close C
  exact tame (h hk x)

theorem stop_slow (hk : 1 ≤ k) (s t : ℝ) :
    dist ((stop A k C).dial s) ((stop A k C).dial t) ≤ 32 / Real.sqrt k * |s - t| := by
  obtain ⟨_, h⟩ := barycentricAverages_holds ‹_› C
  exact (h k hk).slow s t

end OAI.NumberTheory.Transcendence.PeriodBounds.SweepEstimates
