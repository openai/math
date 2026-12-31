module

public import OAI.NumberTheory.Langlands.BT.SuperRay
import OAI.NumberTheory.Langlands.BT.CAT
import OAI.NumberTheory.Langlands.CAT0Basic
import OAI.NumberTheory.Langlands.BTIntervalCompleteness

/-! # The ranked lattice at infinity

Order directions raywise from any common base. Lattice operations are
asymptotic lattice operations, and rank is asymptotic rank per unit time.
-/

public section
namespace OAI.NumberTheory.Langlands.Tits

open _root_.Filter Topology BTMetric

variable {X : Type*} [MetricSpace X] {ξ η : Tits X} {f g : ℝ → X}

theorem Tracks.dist_zero [CAT0 X] (hf : ξ.Tracks f) (hg : ξ.Tracks g) :
    Tendsto (fun t => dist (f t) (g t) / t) atTop (𝓝 0) := by
  simpa using hf.tendsto hg

theorem Tracks.of_dist (hf : ξ.Tracks f)
    (h : Tendsto (fun t => dist (g t) (f t) / t) atTop (𝓝 0)) : ξ.Tracks g := by
  intro x
  have k := h.add (hf x)
  rw [add_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) ht.le

theorem Tracks.raycast [CAT0 X] (hf : ξ.Tracks f) (x : X) {s : ℝ} (hs : 0 ≤ s) :
    Tendsto (fun t => interp x (f t) (s/t)) atTop (𝓝 (ξ.ray x s)) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have k := (hf x).const_mul s
  rw [mul_zero] at k
  refine squeeze_zero' (.of_forall fun _ => dist_nonneg) ?_ k
  filter_upwards [eventually_gt_atTop s] with t ht
  have ht' := hs.trans_lt ht
  rw [← interp_ray_div _ _ hs ht.le]
  refine (dist_interp_interp_le _ _ _ _ (by positivity) ((div_le_one ht').mpr ht.le)).trans_eq ?_
  rw [dist_self]; ring

instance [PartialOrder X] : PartialOrder (Tits X) where
  le ξ η := ∀ x t, ξ.ray x t ≤ η.ray x t
  le_refl _ _ _ := le_rfl
  le_trans _ _ _ h k _ _ := (h ..).trans (k ..)
  le_antisymm _ _ h k := by ext; exact le_antisymm (h ..) (k ..)

theorem ray_mono [PartialOrder X] (h : ξ ≤ η) (x : X) (t : ℝ) :
    ξ.ray x t ≤ η.ray x t := h x t

variable [Lattice X] [Ranked X] [BT X] [BTMetric X] [CompleteSpace X] [CAT0 X]

theorem Tracks.le (hf : ξ.Tracks f) (hg : η.Tracks g)
    (h : ∀ᶠ t in atTop, f t ≤ g t) : ξ ≤ η := by
  have := rankCC X
  have := orderClosedTopology X
  intro x s
  rcases le_total s 0 with hs | hs
  · rw [ξ.ray_nonpos x hs, η.ray_nonpos x hs]
  · exact le_of_tendsto_of_tendsto (hf.raycast x hs) (hg.raycast x hs)
      (h.mono fun _ ht => BT.interp_mono le_rfl ht _)

omit [CompleteSpace X] [CAT0 X] in
private theorem dist_join (x y x' y' : X) :
    dist (x ⊔ y) (x' ⊔ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle ..).trans (add_le_add (dist_sup_right_le ..) ?_)
  rw [sup_comm, sup_comm x' y']
  exact dist_sup_right_le ..

private theorem join_exists (ξ η : Tits X) (o : X) :
    ∃ ζ : Tits X, ζ.Tracks (fun t => ξ.ray o t ⊔ η.ray o t) := by
  have := rankCC X
  apply BT.tracked_of_lower o _ (dist ξ 0 + dist η 0)
  · intro s hs
    simpa only [sup_idem, dist_ray_base _ _ hs.le, mul_add]
      using dist_join (ξ.ray o s) (η.ray o s) o o
  · intro s t hs ht
    rw [← ξ.interp_ray_div o hs.le ht, ← η.interp_ray_div o hs.le ht]
    exact sup_le (BT.interp_mono le_rfl le_sup_left _)
      (BT.interp_mono le_rfl le_sup_right _)

private theorem join_char (ξ η ζ : Tits X) (o : X)
    (h : ζ.Tracks (fun t => ξ.ray o t ⊔ η.ray o t)) (w : Tits X) :
    ζ ≤ w ↔ ξ ≤ w ∧ η ≤ w := by
  have h₁ := (ξ.tracks_ray o).le h (.of_forall fun _ => le_sup_left)
  have h₂ := (η.tracks_ray o).le h (.of_forall fun _ => le_sup_right)
  exact ⟨fun hw => ⟨h₁.trans hw, h₂.trans hw⟩, fun ⟨a,b⟩ =>
    h.le (w.tracks_ray o) (.of_forall fun _ => sup_le (ray_mono a ..) (ray_mono b ..))⟩

omit [CompleteSpace X] [CAT0 X] in
private theorem dist_meet (x y x' y' : X) :
    dist (x ⊓ y) (x' ⊓ y') ≤ dist x x' + dist y y' := by
  refine (dist_triangle ..).trans (add_le_add (dist_inf_right_le ..) ?_)
  rw [inf_comm, inf_comm x' y']
  exact dist_inf_right_le ..

private theorem meet_exists (ξ η : Tits X) (o : X) :
    ∃ ζ : Tits X, ζ.Tracks (fun t => ξ.ray o t ⊓ η.ray o t) := by
  have := rankCC X
  apply BT.tracked_of_upper o _ (dist ξ 0 + dist η 0)
  · intro s hs
    simpa only [inf_idem, dist_ray_base _ _ hs.le, mul_add]
      using dist_meet (ξ.ray o s) (η.ray o s) o o
  · intro s t hs ht
    rw [← ξ.interp_ray_div o hs.le ht, ← η.interp_ray_div o hs.le ht]
    exact le_inf (BT.interp_mono le_rfl inf_le_left _)
      (BT.interp_mono le_rfl inf_le_right _)

private theorem meet_char (ξ η ζ : Tits X) (o : X)
    (h : ζ.Tracks (fun t => ξ.ray o t ⊓ η.ray o t)) (w : Tits X) :
    w ≤ ζ ↔ w ≤ ξ ∧ w ≤ η := by
  have h₁ := h.le (ξ.tracks_ray o) (.of_forall fun _ => inf_le_left)
  have h₂ := h.le (η.tracks_ray o) (.of_forall fun _ => inf_le_right)
  exact ⟨fun hw => ⟨hw.trans h₁, hw.trans h₂⟩, fun ⟨a,b⟩ =>
    (w.tracks_ray o).le h (.of_forall fun _ => le_inf (ray_mono a ..) (ray_mono b ..))⟩

variable [Nonempty X]

theorem bounds (ξ η : Tits X) :
    (∃ ζ, ∀ w, ζ ≤ w ↔ ξ ≤ w ∧ η ≤ w) ∧
    (∃ ζ, ∀ w, w ≤ ζ ↔ w ≤ ξ ∧ w ≤ η) := by
  let o : X := Classical.ofNonempty
  obtain ⟨_, h⟩ := join_exists ξ η o
  obtain ⟨_, k⟩ := meet_exists ξ η o
  exact ⟨⟨_, join_char _ _ _ o h⟩, ⟨_, meet_char _ _ _ o k⟩⟩

noncomputable instance : Lattice (Tits X) where
  sup ξ η := (bounds ξ η).1.choose
  inf ξ η := (bounds ξ η).2.choose
  le_sup_left ξ η := (((bounds ξ η).1.choose_spec _).mp le_rfl).1
  le_sup_right ξ η := (((bounds ξ η).1.choose_spec _).mp le_rfl).2
  inf_le_left ξ η := (((bounds ξ η).2.choose_spec _).mp le_rfl).1
  inf_le_right ξ η := (((bounds ξ η).2.choose_spec _).mp le_rfl).2
  sup_le _ _ _ h k := ((bounds ..).1.choose_spec _).mpr ⟨h, k⟩
  le_inf _ _ _ h k := ((bounds ..).2.choose_spec _).mpr ⟨h, k⟩

theorem Tracks.sup (hf : ξ.Tracks f) (hg : η.Tracks g) :
    (ξ ⊔ η).Tracks (fun t => f t ⊔ g t) := by
  let o : X := Classical.ofNonempty
  obtain ⟨ζ, h⟩ := join_exists ξ η o
  have he : ζ = ξ ⊔ η := by
    apply le_antisymm
    · rw [join_char _ _ _ o h, ← sup_le_iff]
    · rw [sup_le_iff, ← join_char _ _ _ o h]
  rw [← he]
  apply h.of_dist
  have k := (hf o).add (hg o)
  rw [add_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_join ..) ht.le

theorem Tracks.inf (hf : ξ.Tracks f) (hg : η.Tracks g) :
    (ξ ⊓ η).Tracks (fun t => f t ⊓ g t) := by
  let o : X := Classical.ofNonempty
  obtain ⟨ζ, h⟩ := meet_exists ξ η o
  have he : ζ = ξ ⊓ η := by
    symm
    apply le_antisymm
    · rw [meet_char _ _ _ o h, ← le_inf_iff]
    · rw [le_inf_iff, ← meet_char _ _ _ o h]
  rw [← he]
  apply h.of_dist
  have k := (hf o).add (hg o)
  rw [add_zero] at k
  refine squeeze_zero' ?_ ?_ k
  · filter_upwards [eventually_gt_atTop 0] with t ht; positivity
  filter_upwards [eventually_gt_atTop 0] with t ht
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_meet ..) ht.le

omit [Nonempty X] in
private theorem slope_rk (hf : ξ.Tracks f) (x : X) (s : ℝ) (hs : 0 < s) :
    Tendsto (fun t => rk (f t) / t) atTop (𝓝 ((rk (ξ.ray x s) - rk x) / s)) := by
  have := rankCC X
  have h := (((BTMetric.continuous_rk.tendsto _).comp (hf.raycast x hs.le)).sub_const (rk x)).div_const s
  have k : Tendsto (fun t => rk x / t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  rw [← add_zero ((rk _ - _)/_)]
  refine (h.add k).congr' ?_
  filter_upwards [eventually_ge_atTop s] with t ht
  have ht' := hs.trans_le ht
  simp only [Function.comp_apply, BT.rk_interp _ _ (show 0 ≤ s/t by positivity)
    ((div_le_one ht').mpr ht)]
  field_simp
  ring

theorem exists_val : ∃ r : Tits X → ℝ,
    (∀ {ξ f}, Tracks ξ f → Tendsto (fun t => rk (f t) / t) atTop (𝓝 (r ξ))) ∧
    StrictMono r ∧
    ∀ ξ η, r (ξ ⊔ η) + r (ξ ⊓ η) = r ξ + r η := by
  let o : X := Classical.ofNonempty
  let r (ξ : Tits X) := (rk (ξ.ray o 1) - rk o)/1
  have slope {ξ f} (hf : Tracks ξ f) :
      Tendsto (fun t => rk (f t) / t) atTop (𝓝 (r ξ)) :=
    slope_rk hf o _ zero_lt_one
  refine ⟨r, slope, ?_, ?_⟩
  · intro ξ η h
    by_contra! k
    apply h.ne
    apply unique o
    intro s hs
    rcases hs.eq_or_lt with rfl | hs
    · simp
    have hr (ξ) := tendsto_nhds_unique (slope (tracks_ray ξ o)) (slope_rk (tracks_ray ξ o) o s hs)
    rw [hr, hr, div_le_div_iff_of_pos_right hs, sub_le_sub_iff_right] at k
    by_contra ne
    exact k.not_gt (rk_strictMono (lt_of_le_of_ne (ray_mono h.le ..) ne))
  · intro ξ η
    have hf := ξ.tracks_ray o
    have hg := η.tracks_ray o
    refine tendsto_nhds_unique ((slope (hf.sup hg)).add (slope (hf.inf hg)))
      (((slope hf).add (slope hg)).congr fun _ => ?_)
    rw [← add_div, ← add_div, rk_sup_add_rk_inf]

noncomputable instance : Ranked (Tits X) :=
  ⟨exists_val.choose, exists_val.choose_spec.2.1, exists_val.choose_spec.2.2⟩

theorem Tracks.tendsto_rk (hf : ξ.Tracks f) :
    Tendsto (fun t => rk (f t) / t) atTop (𝓝 (rk ξ)) :=
  exists_val.choose_spec.1 hf

theorem rk_ray (ξ : Tits X) (x : X) {s : ℝ} (hs : 0 ≤ s) :
    rk (ξ.ray x s) = rk x + s * rk ξ := by
  rcases hs.eq_or_lt with rfl | hs
  · simp
  rw [tendsto_nhds_unique (ξ.tracks_ray x).tendsto_rk (slope_rk (ξ.tracks_ray x) x s hs),
    mul_div_cancel₀ _ hs.ne']
  ring

@[simp] theorem rk_zero : rk (0 : Tits X) = 0 := by
  let o : X := Classical.ofNonempty
  simpa using (rk_ray 0 o zero_le_one).symm

theorem Tracks.tendsto_gap (hf : ξ.Tracks f) (hg : η.Tracks g) :
    Tendsto (fun t => gap (f t) (g t) / t) atTop (𝓝 (gap ξ η)) := by
  simp_rw [gap, sub_div]
  exact hf.tendsto_rk.sub (hf.inf hg).tendsto_rk

end OAI.NumberTheory.Langlands.Tits
