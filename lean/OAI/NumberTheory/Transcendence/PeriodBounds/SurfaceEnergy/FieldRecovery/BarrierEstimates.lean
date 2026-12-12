module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.Penalty
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryCosts.Rescaling
import OAI.Analysis.Harmonic.ThreeCircles

/-!
# Shielding and tracking (*Arithmetic estimates*, §C.7)

We use disk-log barriers in conformal charts.

* `gain`: from a low bound on a small ball, improve a high bound by
  the difference times an inverse log.
* `shield`: on a region with fine net sampling a low bound, decay to
  the low bound in the interior (super-polynomially).
* `Tracking.of_prerequisites`: a coarse bound, making use of paths.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set Metric Filter MeasureTheory
open scoped Topology ENNReal NNReal unitInterval
open Real

section Gain

/-- Three circles estimate in a convenient form for propagation. -/
theorem disk_gain {u : ℂ → ℝ} {r L B D : ℝ} (hr : 0 < r) (hl : 1 ≤ L) (hd : 0 ≤ D)
    (hs : OAI.Analysis.Harmonic.Subharmonic u (closedBall 0 r))
    (high : ∀ z ∈ closedBall 0 r, u z ≤ B)
    (low : ∀ z ∈ closedBall 0 (exp (-L) * r), u z ≤ B - D)
    (z : ℂ) (hz : z ∈ closedBall 0 (exp (-1) * r)) :
    u z ≤ B - L⁻¹ * D := by
  have hl' : 0 < L := zero_lt_one.trans_le hl
  by_cases h : z ∈ ball 0 (exp (-L) * r)
  · exact (low z (ball_subset_closedBall h)).trans (sub_le_sub_left
      (mul_le_of_le_one_left hd (inv_le_one_of_one_le₀ hl)) _)
  have he : 0 < exp (-L) * r := by positivity
  have hz' := closedBall_subset_closedBall
    (mul_le_of_le_one_left hr.le (exp_le_one_iff.mpr (by norm_num))) hz
  refine ((hs.mono sdiff_subset).three_circles he B (L⁻¹ * D) (log r)
    ?_ (by simpa using fun z hz => high z (sphere_subset_closedBall hz))
    z ⟨hz', h⟩).trans ?_
  · intro w hw
    rw [log_mul (exp_pos _).ne' hr.ne', log_exp, add_sub_cancel_right]
    exact (low w (sphere_subset_closedBall hw)).trans (by field_simp; simp)
  · have l := log_le_log (he.trans_le (not_lt.mp h)) hz
    rw [log_mul (exp_pos _).ne' hr.ne', log_exp] at l
    linear_combination (L⁻¹ * D) * l

variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
variable {A h : ℝ}

/-- Radius carrying low bound. -/
def innerR (A h L : ℝ) : ℝ := A * h * exp (-(L / A))

/-- Output radius coefficient. -/
def gained (A : ℝ) : ℝ := exp (-A) / A

theorem gained_pos (ha : 0 < A) : 0 < gained A := by unfold gained; positivity

theorem innerR_small (ha : 0 < A) (h : ℝ) :
    Tendsto (innerR A h) atTop (𝓝 0) := by
  unfold innerR
  simpa using (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp
    (tendsto_id.atTop_div_const ha))).const_mul (A * h)

/-- Gain at one scale. Only needs subharmonicity where above low. The input low bound
is tested only on the original ball. -/
theorem gain (round : Round S A h) (p : S)
    {u : S → ℝ} {U : Set S} {L B D : ℝ} (hl : 1 ≤ L) (hd : 0 ≤ D)
    (hc : ContinuousOn u (closedBall p (A * h)))
    (hs : SH u U)
    (high : ∀ y ∈ closedBall p (A * h), u y ≤ B)
    (low : ∀ y ∈ closedBall p (A * h),
      y ∉ U ∨ dist y p ≤ innerR A h L → u y ≤ B - D)
    (y : S) (hy : dist y p ≤ gained A * h) :
    u y ≤ B - L⁻¹ * D := by
  obtain ⟨t, r, rfl, ht⟩ := round p
  obtain ⟨z, hz, rfl⟩ := ht.inner _ (exp_pos (-1)) (by simp) (show y ∈ _ from by
    rw [mem_closedBall, ← exp_mul, neg_one_mul, mul_div_right_comm]
    exact hy)
  have maps : MapsTo t (closedBall 0 r) (closedBall (t 0) (A * h)) := by
    rw [mapsTo_iff_image_subset]
    simpa using ht.outer 1 zero_lt_one le_rfl
  refine (le_max_left ..).trans (disk_gain (u := fun w => max ((u ∘ t) w) (B - D))
    ht.scale hl hd ?_ (fun w hw => max_le (high _ (maps hw)) (sub_le_self _ hd)) ?_ z hz)
  · have cc := hc.comp (t.continuousOn.mono ht.source) maps
    refine OAI.Analysis.Harmonic.Subharmonic.of_support (cc.sup continuousOn_const) (fun w hw => ?_)
    rcases le_or_gt ((u ∘ t) w) (B - D) with h | h
    · exact ⟨univ, univ_mem, _, OAI.Analysis.Harmonic.Subharmonic.const _, max_le h le_rfl, fun _ _ => le_max_right ..⟩
    refine ⟨_, ?_, _, hs t, max_le le_rfl h.le, fun _ _ => le_max_left ..⟩
    rw [mem_interior_iff_mem_nhds] at hw
    filter_upwards [hw, cc.continuousAt hw (Ioi_mem_nhds h)] with v hv hv'
    exact ⟨ht.source hv, by_contra fun hn => hv'.not_ge (low _ (maps hv) (.inl hn))⟩
  · intro w hw
    have he : exp (-L) ≤ 1 := exp_le_one_iff.mpr (by linarith only [hl])
    have hw' := closedBall_subset_closedBall (mul_le_of_le_one_left ht.scale.le he) hw
    refine max_le (low _ (maps hw') (.inr ?_)) le_rfl
    unfold innerR
    rw [show -(L / A) = -L * (1 / A) by ring, exp_mul]
    exact ht.outer _ (exp_pos _) he ⟨_, hw, rfl⟩

end Gain

section Shield
variable {S : Type} [MetricSpace S]

/-- A one-step gain yields exponential interior decay, via maximizing against a
radial exponential. Use for discrepancies above a baseline. -/
theorem interior_decay [CompactSpace S] (x : S) {R r b q a M : ℝ}
    (hr : 0 < R) (hs : r ≤ R / 2)
    (hb : 0 ≤ b) (hq : b * r < q)
    {u : S → ℝ} (hc : ContinuousOn u (closedBall x R))
    (hm : 0 ≤ M) (high : ∀ y ∈ closedBall x R, u y ≤ a + M)
    (step : ∀ y, closedBall y r ⊆ closedBall x R →
      ∀ D : ℝ, 0 ≤ D → (∀ z ∈ closedBall y r, u z ≤ a + D) →
      u y ≤ a + D - q * D) :
    u x ≤ a + M * exp (-(b * (R / 2))) := by
  have hx := mem_closedBall_self (x := x) hr.le
  let w (y : S) := (u y - a) * exp (-(b * dist y x))
  have wx : w x = u x - a := by simp [w]
  obtain ⟨y, hy, max⟩ := isClosed_closedBall.isCompact.exists_isMaxOn
    ⟨_, hx⟩ (show ContinuousOn w _ by unfold w; fun_prop)
  refine sub_le_iff_le_add'.mp (wx.ge.trans ((max hx).trans ?_))
  rcases le_or_gt (w y) 0 with h | h
  · exact h.trans (by positivity)
  rcases le_or_gt (R / 2) (dist y x) with he | he
  · exact mul_le_mul (sub_le_iff_le_add'.mpr (high y hy))
      (exp_le_exp.mpr (by gcongr)) (exp_pos _).le hm
  -- Cannot win in the interior.
  exfalso
  have sub : closedBall y r ⊆ closedBall x R :=
    closedBall_subset_closedBall' (by linarith only [he, hs])
  let D := w y * exp (b * (r + dist y x))
  have hd : 0 < D := mul_pos h (exp_pos _)
  have recenter (z : S) : u z = a + w z * exp (b * dist z x) := by
    unfold w
    rw [mul_assoc, ← exp_add, neg_add_cancel, exp_zero, mul_one]
    ring
  have hstep := step y sub D hd.le (fun z hz => by
    rw [recenter z]
    exact add_le_add le_rfl (mul_le_mul (max (sub hz))
      (exp_le_exp.mpr (mul_le_mul_of_nonneg_left
        ((dist_triangle z y x).trans (add_le_add hz le_rfl)) hb))
      (exp_pos _).le h.le))
  have eqn : u y = a + D * exp (-(b * r)) := by
    dsimp only [D]
    rw [mul_assoc, ← exp_add, show b * (r + dist y x) + -(b * r) = b * dist y x by ring]
    exact recenter y
  -- 1 - q is strictly less than exp(-b*r).
  have lt : 1 - q < exp (-(b * r)) :=
    lt_of_lt_of_le (by linarith only [hq]) (add_one_le_exp _)
  rw [eqn] at hstep
  linarith only [hstep, mul_lt_mul_of_pos_left lt hd]

/-- Choosing the log annulus width: constant times inverse root to get inside a hole.
K lens constant, d scaling, A B net constants. -/
theorem fit_hole {K d A : ℝ} (hk : 0 < K) (hd : 0 < d) (ha : 0 < A) (B : ℝ) :
    ∃ J : ℝ, 0 < J ∧ ∀ᶠ h in fine,
      1 ≤ J / √h ∧ ∀ c : ℝ, 0 < c → |log c| ≤ B / √h →
      innerR K (d * h) (J / √h) ≤ c ^ A * h / A := by
  let J := K * (|B| * A + 1)
  have hj : 0 < J := by unfold J; positivity
  refine ⟨J, hj, ?_⟩
  filter_upwards [fine_pos, (fine_small.comp fine_sqrt).eventually (ge_mem_nhds hj),
    tiny_small.eventually (ge_mem_nhds (show 0 < 1 / (K * d * A) by positivity))]
    with h hp hs ht
  have hp' : 0 < √h := by positivity
  refine ⟨(one_le_div hp').mpr hs, fun c hc hlog => ?_⟩
  have le : -(|B| / √h) ≤ log c :=
    (neg_le_neg (div_le_div_of_nonneg_right (le_abs_self _) hp'.le)).trans (abs_le.mp hlog).1
  rw [rpow_def_of_pos hc]
  calc
    _ = K * (d * h) * (tiny h * exp (- (|B| / √h) * A)) := by
      unfold innerR tiny J
      rw [← exp_add]
      congr 2
      field_simp
      ring
    _ ≤ K * (d * h) * ((1 / (K * d * A)) * exp (log c * A)) := by gcongr
    _ = _ := by field_simp

variable [ChartedSpace ℂ S] [CompactSpace S]

/-- Shield. One can use U the perforated surface, or a portion thereof; or
a different perforated surface, if locally matching. -/
def BarrierAt {ι : Type} (P : ι → Port S) (M R e : ℝ) : Prop :=
  ∀ {u : S → ℝ} {U : Set S} {a : ℝ} (x : S),
    0 ≤ a →
    ContinuousOn u (closedBall x R) →
    SH u U →
    (∀ y ∈ closedBall x R, u y ≤ M) →
    (∀ y ∈ closedBall x R, y ∉ U → u y ≤ a) →
    (∀ i, ∀ y ∈ closedBall x R, y ∈ (P i).disk → u y ≤ a) →
    u x ≤ a + e

theorem shield_exp (ht : Tape S) {A : ℝ} (ha : 0 < A) (B : ℝ) {R : ℝ} (hr : 0 < R) :
    ∃ b : ℝ, 0 < b ∧ ∀ᶠ h in fine, ∀ (c : ℝ), |log c| ≤ B / √h →
      ∀ (ι : Type) (P : ι → Port S), BufferedNet A h c P →
      ∀ M, 0 ≤ M → BarrierAt P M R (M * tiny h ^ b) := by
  obtain ⟨K, hk', round⟩ := ht.round
  have hk : 0 < K := zero_lt_one.trans_le hk'
  let d := A / gained K
  have hd : 0 < d := div_pos ha (gained_pos hk)
  obtain ⟨J, hj, fit⟩ := fit_hole hk hd ha B
  let W := K * d + A
  have hw : 0 < W := by unfold W; positivity
  let b := 1 / (2 * J * W)
  have hb : 0 < b := by unfold b; positivity
  have tend : Tendsto (fun h => d * h) fine fine :=
    tendsto_nhdsWithin_iff.mpr ⟨by simpa using fine_small.const_mul d,
      fine_pos.mono (fun _ hp => mul_pos hd hp)⟩
  refine ⟨b * (R / 2), by positivity, ?_⟩
  filter_upwards [fine_pos, tend.eventually round, fit,
    (fine_small.const_mul W).eventually (ge_mem_nhds (show W * 0 < R / 2 by
      rw [mul_zero]; positivity))]
    with h hp rnd ⟨hl, inside⟩ small
  intro c hc ι P n M hm u U a x nonneg cont sh high low holes
  have hp' : 0 < √h := by positivity
  have hq : b / √h * (W * h) < (J / √h)⁻¹ := by
    unfold b
    field_simp
    rw [sq_sqrt hp.le]
    linarith only [hp]
  unfold tiny
  rw [← exp_mul, show -(√h)⁻¹ * (b * (R / 2)) = -(b / √h * (R / 2)) by ring]
  apply interior_decay x hr small (div_nonneg hb.le hp'.le) hq cont hm
    (fun y hy => (high y hy).trans (le_add_of_nonneg_left nonneg))
  intro y hsub D hD hhigh
  obtain ⟨i, hi⟩ := n.cover y
  have sub : closedBall (P i).center (K * (d * h)) ⊆ closedBall y (W * h) :=
    closedBall_subset_closedBall' (by unfold W; rw [dist_comm]; linarith only [hi])
  refine gain rnd _ hl hD (cont.mono (sub.trans hsub)) sh
    (fun z hz => hhigh z (sub hz)) ?_ y ?_
  · intro z hz hor
    rw [add_sub_cancel_right]
    exact hor.elim (low z (hsub (sub hz))) (fun hi => holes i z (hsub (sub hz))
      (n.inner i (hi.trans (inside c n.rel.1 hc))))
  · rw [← mul_assoc, show gained K * d = A by
      unfold d; exact mul_div_cancel₀ A (gained_pos hk).ne']
    exact hi

theorem shield (ht : Tape S) {A : ℝ} (ha : 0 < A) (B : ℝ)
    {M : ℝ} (hm : 0 ≤ M) {R : ℝ} (hr : 0 < R) (n : ℕ) :
    ∀ᶠ h in fine, ∀ (c : ℝ), |log c| ≤ B / √h →
      ∀ (ι : Type) (P : ι → Port S), BufferedNet A h c P →
        BarrierAt P M R (h ^ n) := by
  obtain ⟨b, hb, h⟩ := shield_exp ht ha B hr
  filter_upwards [h, tiny_eventually M hb n] with h sh e
  intro c hc ι P hp u U a x nonneg cont hu high low holes
  exact (sh c hc ι P hp M hm x nonneg cont hu high low holes).trans
    (add_le_add le_rfl e)

end Shield

section Track
variable {S : Type} [MetricSpace S] [ChartedSpace ℂ S]
variable {A h r G : ℝ}

/-- Propagate between points of a chain. D is a deficit at the start. -/
theorem relay (rnd : Round S A h)
    (half : r + r ≤ gained A * h)
    (hg : 1 ≤ G) (hin : innerR A h G ≤ r)
    {n : ℕ} (p : ℕ → S) (chain : ∀ k < n, dist (p (k + 1)) (p k) ≤ r)
    {v : S → ℝ} (hc : Continuous v) {U : Set S} (hs : SH v U)
    {B D : ℝ} (hd : 0 ≤ D)
    (start : ∀ y, dist y (p 0) ≤ r → v y ≤ B - D)
    (localBounds : ∀ k < n, ∀ y, dist y (p k) ≤ A * h →
      v y ≤ B ∧ (y ∉ U → v y ≤ B - D)) :
    ∀ k ≤ n, ∀ y, dist y (p k) ≤ r → v y ≤ B - (G⁻¹) ^ k * D := by
  have hg' : 0 < G := zero_lt_one.trans_le hg
  intro k hk
  induction k with
  | zero => simpa using start
  | succ k ih =>
    intro y hy
    rw [pow_succ', mul_assoc]
    refine gain rnd (p k) hg (by positivity) hc.continuousOn hs
      (fun z hz => (localBounds k hk z hz).1) ?_ y
      ((dist_triangle ..).trans ((add_le_add hy (chain k hk)).trans half))
    rintro z hz (h | h)
    · exact ((localBounds k hk z hz).2 h).trans (sub_le_sub_left
        (mul_le_of_le_one_left hd (pow_le_one₀ (by positivity) (inv_le_one_of_one_le₀ hg))) _)
    · exact ih (by omega) z (h.trans hin)

/-- Chain bound for tracking. Compare u to a fixed point. Throughout the
chain, distance bounded by D + O(L), or O(L) on holes. Thus we start
with at least D deficit, and relay some fixed fraction all the way to
the end: there the distance is D by definition so the surviving deficit
is O(L), thus D = O(L). -/
theorem chain_est (rnd : Round S A h) (hr : 0 ≤ r) (rh : r ≤ A * h)
    (half : r + r ≤ gained A * h)
    (hg : 1 ≤ G) (hin : innerR A h G ≤ r)
    {n : ℕ} (p : ℕ → S) (chain : ∀ k < n, dist (p (k + 1)) (p k) ≤ r)
    {X : Type*} [MetricSpace X] [WSpace X] {ι : Type} {P : ι → Port S}
    (start : ∃ i, closedBall (p 0) r ⊆ (P i).disk)
    {L : ℝ} (hL : 0 ≤ L) (f : S → X)
    (osc : ∀ x y, dist x y ≤ A * h → dist (f x) (f y) ≤ L)
    {a : ι → X} (ha : ∀ i, ∀ x ∈ (P i).disk, dist (f x) (a i) ≤ L)
    {u : S → X} (hu : Filled P a u)
    (maximal : ∀ x, dist (u x) (f x) ≤ dist (u (p n)) (f (p n))) :
    dist (u (p n)) (f (p n)) ≤ ((n + 2) / (G⁻¹) ^ n) * L := by
  let X₀ := f (p n)
  let v y := dist (u y) X₀
  let D := v (p n)
  have hd : 0 ≤ D := dist_nonneg
  let B := D + (n + 2) * L
  have bounds (k : ℕ) (hk : k ≤ n) (y : S) (hy : dist y (p k) ≤ A * h) :
      v y ≤ B ∧ (y ∉ ocean P → v y ≤ B - D) := by
    have endpt : dist (f (p k)) X₀ ≤ n * L := by
      refine (dist_le_Ico_sum_of_dist_le (f := f ∘ p) hk (d := fun _ => L)
        (fun _ hj => (dist_comm ..).le.trans (osc _ _ ((chain _ hj).trans rh)))).trans ?_
      rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le ..) hL
    have tri : v y ≤ dist (u y) (f y) + (L + n * L) :=
      (dist_triangle ..).trans (add_le_add le_rfl ((dist_triangle ..).trans
        (add_le_add (osc _ _ hy) endpt)))
    unfold B
    refine ⟨by linarith only [tri, hL, show dist (u y) (f y) ≤ D from maximal _],
      fun hn => ?_⟩
    obtain ⟨i, hi⟩ := mem_iUnion.mp (not_not.mp hn)
    have dy : dist (u y) (f y) ≤ L := by
      rw [hu.eq i hi, dist_comm]; exact ha i y hi
    linarith only [tri, dy]
  have final : D ≤ B - (G⁻¹) ^ n * D := by
    apply relay rnd half hg hin p chain (v := v)
      (hu.continuous.dist continuous_const) (U := ocean P)
      (fun t => (hu.weakHarmonic t).psh_dist (WHolo.const _ _)) hd _
      (fun k hk => bounds k hk.le) n le_rfl (p n) (by rwa [dist_self])
    intro y hy
    obtain ⟨i, hi⟩ := start
    exact (bounds 0 (Nat.zero_le n) y (hy.trans rh)).2
      (not_not.mpr (mem_iUnion.mpr ⟨i, hi hy⟩))
  have hg' : 0 < G := zero_lt_one.trans_le hg
  change D ≤ _
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]
  unfold B at final
  linarith only [final]

end Track

universe u

theorem Tracking.of_prerequisites : Tracking.{u} where
  tracks A h δ ha hp hd := by
    have ha' : 0 < A := zero_lt_one.trans_le ha
    have hgained := gained_pos ha'
    let r := min δ (min (A * h) (gained A * h / 2))
    have hr : 0 < r := by unfold r; positivity
    obtain ⟨G, hg, hin⟩ := ((eventually_ge_atTop 1).and
      ((innerR_small ha' h).eventually (ge_mem_nhds hr))).exists
    have hg' : 0 < G := zero_lt_one.trans_le hg
    obtain ⟨n, hn⟩ := exists_nat_gt (2 / r)
    have hn' : 0 < (n : ℝ) := lt_trans (by positivity) hn
    refine ⟨((n : ℝ) + 2) / (G⁻¹) ^ n, by positivity, ?_⟩
    intro S _ _ _ _ X _ _ _ _ _ _ _ ι _ P _ rnd net L hL f hf osc a hh u hu x
    obtain ⟨y, -, max⟩ := isCompact_univ.exists_isMaxOn ⟨x, trivial⟩
      (hu.continuous.dist hf).continuousOn
    obtain ⟨i, γ, start, lip, stop⟩ := net y
    let t (k : ℕ) : ℝ := 1 - k / n
    let p := γ ∘ t
    have p₀ : p 0 = γ 1 := by simp [p, t]
    rw [← show p n = y by simp [p, t, hn'.ne', start]] at max
    obtain ⟨rd, rh, half⟩ := show r ≤ δ ∧ r ≤ A * h ∧ r ≤ gained A * h / 2 by
      simpa only [le_min_iff] using (show r ≤ min δ (min (A * h) (gained A * h / 2)) from le_rfl)
    refine (max (mem_univ x)).trans (chain_est rnd hr.le rh (by linarith only [half])
      hg hin p ?_ ⟨i, by rw [p₀]; exact (closedBall_subset_closedBall rd).trans stop⟩
      hL f osc hh hu (fun z => max (mem_univ z)))
    have mem (k : ℕ) (hk : k ≤ n) : t k ∈ Icc 0 1 :=
      ⟨sub_nonneg.mpr ((div_le_one hn').mpr (by exact_mod_cast hk)), sub_le_self _ (by positivity)⟩
    intro k hk
    refine (lip.dist_le_mul _ (mem _ hk) _ (mem _ hk.le)).trans ?_
    rw [NNReal.coe_ofNat, dist_comm, Real.dist_eq,
      show t k - t (k + 1) = 1 / n by unfold t; push_cast; ring,
      abs_of_pos (by positivity), mul_one_div]
    exact (div_le_iff₀ hn').mpr ((div_le_iff₀' hr).mp hn.le)

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery
