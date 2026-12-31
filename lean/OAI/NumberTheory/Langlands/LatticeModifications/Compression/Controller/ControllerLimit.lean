module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller
public import OAI.NumberTheory.Langlands.EN.SplitDefs
import OAI.Geometry.Langlands.CAT0ConvexCompactness
import OAI.NumberTheory.Langlands.SplitTest
import OAI.NumberTheory.Langlands.CapMetric

/-!
# Controller characterization of thermal averaging (`heat:average`)

On appending a sufficiently large controller, the orbit shell is centered
very near `hot ⊗ average`. Also its radius tends to the distance to the
average.

We prove this by first using near-maximal controllers C to estimate the
distance to the high cap. Enlarge to (A,C) with A fresh. New center must be
near old center ⊗ hot A, by variance. Hence the latter is almost invariant
by adding from A. By split projection we can simply drop C now, retaining
approximate invariance. Use weak convex compactness to get the high cap at
distance at most the limiting radius.

This uses split compatibility, not control.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller

open Geometry.Langlands

open EN Lab _root_.Filter Topology

variable {H : Geo finiteKit} [Split H] (A : ALab finiteKit)
  (T : ℝ) (x : State H A.lab)

private lemma approx (C : Lab finiteKit) {ε : ℝ} (he : 0 ≤ ε)
    (h : radius A T x (A.lab.prod C)^2 ≤ radius A T x C ^ 2 + (ε/2)^2) :
    ∃ y, dist y x ≤ radius A T x C ∧
      displacement (Shift.reg A).gate (anchor H A.lab T ⊗ₑ y) ≤ ε := by
  let p := center A T x C
  refine ⟨(split p).2, ?_, ?_⟩
  · simpa [radius,p] using dist_split_snd_le p (anchor H C T ⊗ₑ x)

  let D := A.lab.prod C
  let q := center A T x D
  let t := anchor H A.lab T
  let e := ((Gate.refl D).prod (Gate.refl A.lab)).trans (.assoc ..)
  have hd : dist (t ⊗ₑ p) (push e q) ≤ ε/2 :=
    le_of_sq_le_sq (le_of_add_le_add_left
      ((enlarge A T x C (.refl D)).1.trans h)) (by positivity)
  let j := op A D Prod.fst
  let g := (e.symm.trans j).trans e
  have hg : displacement g (push e q) = 0 := by
    unfold g
    rw [displacement_eq_zero, push_trans, push_trans _ j, push_symm_push,
      show push j q = q from fixed ..]
  refine ((splitRetraction_split H).disp_prepend_snd_le p t _ g (fun _ _ _ => rfl)).trans ?_
  have := (abs_le.mp (abs_displacement_sub_le g (t ⊗ₑ p) (push e q))).2
  rw [hg, sub_zero] at this
  linarith only [this, hd]

omit [Split H] in
private lemma feasible (r : ℝ) (h : ∀ ε > 0, ∃ y, dist y x ≤ r ∧
    displacement (Shift.reg A).gate (anchor H A.lab T ⊗ₑ y) ≤ ε) :
    dist x (average A T x) ≤ r := by
  let ρ y := displacement (Shift.reg A).gate (anchor H A.lab T ⊗ₑ y)
  let S (ε : Set.Ioi (0 : ℝ)) := Metric.closedBall x r ∩ {y | ρ y ≤ ε.val}
  let one : Set.Ioi (0 : ℝ) := ⟨1,show (0 : ℝ) < 1 by norm_num⟩
  suffices ∃ y, ∀ i, y ∈ S i by
    obtain ⟨y,hy⟩ := this
    have high : High (.reg A) y T := by
      rw [High, ← displacement_eq_zero]
      exact le_antisymm (le_of_forall_gt_imp_ge_of_dense (fun ε he => (hy ⟨ε,he⟩).2))
        (displacement_nonneg ..)
    exact ((proj_average A T x).min high).trans ((dist_comm ..).le.trans (hy one).1)
  refine geoCompact_directed S ?_ ?_ ⟨one,
    Metric.isBounded_closedBall.subset Set.inter_subset_left⟩ ?_ (fun ε => h _ ε.property)
  · exact fun _ => Metric.isClosed_closedBall.inter
      (isClosed_le (by unfold ρ displacement; fun_prop) continuous_const)
  · intro ε
    refine (geoConvex_closedBall ..).inter ?_
    intro a (ha : ρ a ≤ _) b (hb : ρ b ≤ _) t ht ht'
    have mix := displacement_interp_le (Shift.reg A).gate (anchor H A.lab T ⊗ₑ a)
      (anchor H A.lab T ⊗ₑ b) ht ht'
    rw [interp_tens, interp_self] at mix
    have := sub_nonneg.mpr ht'
    change ρ _ ≤ _
    unfold ρ at *
    linear_combination mix + (1-t)*ha + t*hb
  · intro a b
    exact ⟨min a b, fun _ hy => ⟨hy.1, le_trans (show ρ _ ≤ _ from hy.2) (min_le_left a.val b.val)⟩,
      fun _ hy => ⟨hy.1, le_trans (show ρ _ ≤ _ from hy.2) (min_le_right a.val b.val)⟩⟩

lemma radius_lub : IsLUB (Set.range (radius A T x)) (dist x (average A T x)) := by
  refine ⟨by rintro _ ⟨C,rfl⟩; exact radius_le .., fun r hr => feasible A T x r ?_⟩
  intro ε he
  let s := Set.range fun C => radius A T x C ^ 2
  have hb : BddAbove s := by
    refine ⟨r^2, ?_⟩
    rintro _ ⟨C,rfl⟩
    exact pow_le_pow_left₀ (shell A T x C).nonneg (hr (Set.mem_range_self C)) _
  have hn : s.Nonempty := ⟨_,Set.mem_range_self finiteKit.unit⟩
  obtain ⟨_,⟨C,rfl⟩,hc⟩ := exists_lt_of_lt_csSup hn
    (show sSup s - (ε/2)^2 < _ from sub_lt_self _ (by positivity))
  have hl : radius A T x (A.lab.prod C)^2 ≤ radius A T x C ^ 2 + (ε/2)^2 :=
    (le_csSup hb (Set.mem_range_self _)).trans (sub_le_iff_le_add.mp hc.le)
  obtain ⟨y,hy,h⟩ := approx A T x C he.le hl
  exact ⟨y,hy.trans (hr (Set.mem_range_self _)),h⟩

lemma tendsto_radius :
    Tendsto (radius A T x) larger (𝓝 (dist x (average A T x))) := by
  refine tendsto_order.2 ⟨fun b hb => ?_,fun _ hb =>
    Eventually.of_forall fun _ => lt_of_le_of_lt (radius_le ..) hb⟩
  obtain ⟨_,⟨C,rfl⟩,hc,_⟩ := (radius_lub A T x).exists_between hb
  exact (eventually_radius A T x C).mono fun _ => lt_of_lt_of_le hc

lemma tendsto_center :
    Tendsto (fun C => dist (center A T x C) (anchor H C T ⊗ₑ average A T x)) larger (𝓝 0) := by
  let r := dist x (average A T x)
  have h : Tendsto (fun C => √(r^2 - radius A T x C ^ 2)) larger (𝓝 0) := by
    rw [show (0 : ℝ) = √(r^2-r^2) by simp]
    exact
      ((tendsto_const_nhds (x := r^2)).sub ((tendsto_radius A T x).pow 2)).sqrt
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun C => Real.le_sqrt_of_sq_le (le_sub_iff_add_le'.mpr (variance_average A T x C))) h

lemma tendsto_split :
    Tendsto (fun C => (split (center A T x C)).2) larger (𝓝 (average A T x)) := by
  refine tendsto_iff_dist_tendsto_zero.mpr
    (squeeze_zero (fun _ => dist_nonneg) (fun C => ?_) (tendsto_center A T x))
  simpa only [split_tens] using dist_split_snd_le (center A T x C)
    (anchor H C T ⊗ₑ average A T x)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller

@[expose] section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller

open EN Lab _root_.Filter Topology

/-- An isometric context (allowing a spectator controller). -/
structure Context (H : Geo finiteKit) (M L : Lab finiteKit) where
  app : State H M → State H L
  isometry : Isometry app
  lift (C : Lab finiteKit) : State H (C.prod M) → State H (C.prod L)
  isometry_lift C : Isometry (lift C)
  lift_tens C x y : lift C (x ⊗ₑ y) = x ⊗ₑ app y

variable {H : Geo finiteKit} {M L N : Lab finiteKit}

namespace Context

def id (H : Geo finiteKit) (M : Lab finiteKit) : Context H M M :=
  ⟨_root_.id, isometry_id, fun _ => _root_.id, fun _ => isometry_id, fun _ _ _ => rfl⟩

def trans (f : Context H M N) (g : Context H N L) : Context H M L where
  app x := g.app (f.app x)
  isometry := g.isometry.comp f.isometry
  lift C x := g.lift C (f.lift C x)
  isometry_lift C := (g.isometry_lift C).comp (f.isometry_lift C)
  lift_tens C x y := by rw [lift_tens, lift_tens]

def gate (H : Geo finiteKit) (e : Gate M L) : Context H M L where
  app := push e
  isometry := isometry_push e
  lift C := push ((Gate.refl C).prod e)
  isometry_lift _ := isometry_push _
  lift_tens C x y := by rw [push_prod, push_refl]

def right (M : Lab finiteKit) (y : State H L) : Context H M (M.prod L) where
  app x := x ⊗ₑ y
  isometry := Isometry.of_dist_eq fun _ _ => dist_tens_tens_right ..
  lift _ x := push (.assoc ..) (x ⊗ₑ y)
  isometry_lift _ := Isometry.of_dist_eq fun _ _ => by rw [dist_push, dist_tens_tens_right]
  lift_tens _ _ _ := push_assoc ..

def left (y : State H L) (M : Lab finiteKit) : Context H M (L.prod M) where
  app x := y ⊗ₑ x
  isometry := isometry_tens y _
  lift _ x := push (.swap12 ..) (y ⊗ₑ x)
  isometry_lift _ := (isometry_push _).comp (isometry_tens y _)
  lift_tens _ _ _ := push_swap12 ..

end Context

/-- Controller family `u` tracks a fixed state x plus the hot controller. -/
def Tracks (T : ℝ) (u : ∀ C, State H (Lab.prod C M)) (x : State H M) : Prop :=
  Tendsto (fun C => dist (u C) (anchor H C T ⊗ₑ x)) larger (𝓝 0)

lemma Tracks.lift {T u x} (h : Tracks T u x) (f : Context H M L) :
    Tracks T (fun C => f.lift C (u C)) (f.app x) := by
  unfold Tracks
  simpa only [← f.lift_tens, (f.isometry_lift _).dist_eq]

lemma tracks_center [Split H] (A : ALab finiteKit) (T : ℝ) (x : State H A.lab) :
    Tracks T (center A T x) (average A T x) :=
  tendsto_center ..

lemma Tracks.dist {T u v} {x y : State H M}
    (h : Tracks T u x) (k : Tracks T v y) :
    Tendsto (fun C => dist (u C) (v C)) larger (𝓝 (dist x y)) := by
  unfold Tracks at *
  apply tendsto_iff_dist_tendsto_zero.mpr
  have := h.add k
  rw [add_zero] at this
  refine squeeze_zero (fun _ => dist_nonneg) (fun C => ?_) this
  rw [← dist_tens_tens_left (anchor H C T) x y]
  exact dist_dist_dist_le ..

lemma Tracks.unique {T u} {x y : State H M} (h : Tracks T u x) (k : Tracks T u y) :
    x = y :=
  dist_eq_zero.mp (tendsto_nhds_unique_of_eventuallyEq (h.dist k) tendsto_const_nhds
    (Eventually.of_forall fun _ => dist_self _))

variable [Split H] (T : ℝ) (A : ALab finiteKit) (x : State H A.lab)
  (B : ALab finiteKit) (y : State H B.lab)

/-- Variance bound under approximate inclusion of the controller orbits,
in isometric contexts. Apply both ways if orbits are Hausdorff-close. -/
lemma orbit_near (f : Context H A.lab M) (g : Context H B.lab M)
    {ε : ℝ}
    (h : ∀ C i, ∃ j, dist (f.lift C (orbit A T x C i)) (g.lift C (orbit B T y C j)) ≤ ε) :
    dist x (average A T x) ^ 2 + dist (f.app (average A T x)) (g.app (average B T y)) ^ 2 ≤
      (dist y (average B T y) + ε) ^ 2 := by

  have hd := ((tracks_center A T x).lift f).dist ((tracks_center B T y).lift g)
  exact le_of_tendsto_of_tendsto' (((tendsto_radius A T x).pow 2).add (hd.pow 2))
    (((tendsto_radius B T y).add_const ε).pow 2)
    (fun C => (((shell A T x C).map (f.isometry_lift C)).near
      ((shell B T y C).map (g.isometry_lift C)) (h C)).1)

/-- Uniform pointwise comparison in isometric contexts. -/
lemma orbit_le (f g : Context H A.lab M) {ε : ℝ}
    (h : ∀ C i, dist (f.lift C (orbit A T x C i)) (g.lift C (orbit A T x C i)) ≤ ε) :
    dist (f.app (average A T x)) (g.app (average A T x)) ≤ ε := by
  refine le_of_tendsto' (((tracks_center A T x).lift f).dist ((tracks_center A T x).lift g)) ?_
  intro C
  have k := orbit_mean A T x C
  apply (mul_le_mul_iff_right₀ k.weights.pos).mp
  refine ((k.map (f.isometry_lift C)).dist_le (k.map (g.isometry_lift C))).trans ?_
  rw [Finset.sum_mul]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h C i) zero_le_one

lemma cost_le (d : ℝ)
    (h : ∀ C i, dist (anchor H C T ⊗ₑ x) (orbit A T x C i) ≤ d) :
    dist x (average A T x) ≤ d :=
  le_of_tendsto' (tendsto_radius A T x) fun C => (shell A T x C).radius_le (h C)

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Controller

