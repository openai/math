module

public import OAI.NumberTheory.Transcendence.Schanuel.Leakage.Calibration

/-!
# Geometry of lifted disks

Robust finite menus of disks, and choice of the two circle radii.
Auxiliary to the assembly proof of `DiskCalibration`.
-/

@[expose] public section
noncomputable section

open scoped OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts

open Matrix Metric Set Filter
open scoped Matrix.Norms.L2Operator Kronecker Topology
open Presentation Circuit
open Real (exp)
open Curves
open Meromorphic (Point Core)

variable {k : Type} [Field k] [Algebra k ℂ] {L : Line k} {A : Cover L}
variable {H J : ℝ}

lemma e_two : 2 ≤ exp 1 := by linarith [Real.add_one_le_exp 1]

lemma gap (hH : 4 ≤ H) (r s : ℝ) (h : r + H ≤ s) :
    16 * exp r ≤ exp s := by
  have h16 : 16 ≤ exp H := calc
    _ = (2:ℝ)^4 := by norm_num
    _ ≤ (exp 1)^4 := pow_le_pow_left₀ (by norm_num) e_two _
    _ ≤ _ := by rw [← Real.exp_nat_mul]; simpa using hH
  calc
    _ ≤ exp H * exp r := by gcongr
    _ ≤ _ := by rw [mul_comm, ← Real.exp_add]; exact Real.exp_le_exp.mpr h

def radius (H : ℝ) := exp (-2 * H) / 2

def RadiusOK (H b : ℝ) : Prop := radius H / 2 ≤ b ∧ b ≤ radius H

lemma radius_pos (H : ℝ) : 0 < radius H := half_pos (Real.exp_pos _)

lemma RadiusOK.pos {b : ℝ} (h : RadiusOK H b) : 0 < b :=
  (half_pos (radius_pos H)).trans_le h.1

lemma RadiusOK.upper {b : ℝ} (h : RadiusOK H b) : b ≤ exp (-2 * H) :=
  h.2.trans (half_le_self (Real.exp_pos _).le)

lemma radius_lower (hH : 4 ≤ H) :
    8 * exp (-3 * H) ≤ radius H := by
  unfold radius
  linarith [gap hH (-3*H) (-2*H) (by linarith)]

lemma RadiusOK.lower {b : ℝ} (h : RadiusOK H b) (hH : 4 ≤ H) : exp (-3 * H) ≤ b := by
  linarith [radius_lower hH, Real.exp_pos (-3*H), h.1]

def queried (H : ℝ) (P R : ℂ) : Set ℂ :=
  { z | dist z R ≤ exp (-2 * H) ∧ exp (-3 * H) ≤ dist z P }

lemma compact_queried (H : ℝ) (P R : ℂ) : IsCompact (queried H P R) :=
  (isCompact_closedBall R (exp (-2 * H))).inter_right
    (isClosed_le continuous_const (continuous_id.dist continuous_const))

variable {P R : ℂ}

lemma circle (hH : 4 ≤ H) (P : ℂ) {r : ℂ} (hr : dist r R ≤ exp (-6 * H)) :
    ∃ b : ℝ, RadiusOK H b ∧ ∀ z : ℂ, dist z r = b → z ∈ queried H P R := by
  have low := radius_lower hH
  have pos := radius_pos H
  have aux (z : ℂ) (hz : dist z r ≤ radius H) : dist z R ≤ exp (-2 * H) := by
    unfold radius at hz
    linarith [gap hH (-6*H) (-2*H) (by linarith), Real.exp_pos (-6*H), dist_triangle z r R]
  by_cases h : dist r P ≤ radius H * 3 / 4
  · refine ⟨radius H, ⟨half_le_self pos.le, le_rfl⟩, fun z hz => ⟨aux z hz.le, ?_⟩⟩
    linarith [dist_triangle_right z r P]
  · have h2 := half_le_self pos.le
    refine ⟨radius H/2, ⟨le_rfl, h2⟩, fun z hz => ⟨aux z (hz.trans_le h2), ?_⟩⟩
    linarith [dist_triangle_left r P z]

lemma loose (hH : 4 ≤ H) {z : ℂ} (h : dist z P ≤ exp (-6 * H)) :
    z ∈ ball P (exp (-H)) :=
  h.trans_lt (Real.exp_lt_exp.mpr (by linarith))

lemma near_core (hH : 4 ≤ H) {z : ℂ} (core : Core L H P) (h : dist z P ≤ exp (-6 * H)) :
    Core L (H+1) z :=
  core.near (by linarith) (h.trans (Real.exp_le_exp.mpr (by linarith)))

lemma compact_core {s : Set ℂ} (hs : IsCompact s) (h : s ⊆ Meromorphic.Base L) :
    ∃ J : ℝ, 0 ≤ J ∧ ∀ z ∈ s, Core L J z := by
  have ev : ∀ᶠ J in atTop, ∀ x ∈ Meromorphic.poles L, ∀ z ∈ s, exp (-J) ≤ dist z x := by
    rw [Finset.eventually_all]
    intro x hx
    have hx' : x ∉ s := fun hxs => h hxs hx
    obtain ⟨δ, hd, hb⟩ := Metric.isOpen_iff.mp hs.isClosed.isOpen_compl x hx'
    filter_upwards [Real.tendsto_exp_neg_atTop_nhds_zero.eventually (gt_mem_nhds hd)] with J hJ
    exact fun z hz => le_of_not_gt fun hlt => hb (hlt.trans hJ) hz
  obtain ⟨C, hC⟩ := hs.exists_bound_of_continuousOn continuousOn_id
  obtain ⟨J, ⟨h0, h1⟩, he⟩ := (((eventually_ge_atTop (0:ℝ)).and
    (Real.tendsto_exp_atTop.eventually (eventually_ge_atTop C))).and ev).exists
  exact ⟨J, h0, fun z hz => ⟨(hC z hz).trans h1, fun x hx => he x hx z hz⟩⟩

section

variable {Z : Type} {p p' r r' : Point A Z}

/-- Actual endpoints are obtained by flat motion in the tiny ball. -/
structure NearbyMarkings (H : ℝ) (P : ℂ) (p p' : Point A Z) : Prop where
  near : dist p.z P ≤ exp (-6 * H)
  near' : dist p'.z P ≤ exp (-6 * H)
  move : p.move p'.z = p'

lemma NearbyMarkings.via (h : NearbyMarkings H P p p') (hH : 4 ≤ H) (core : Core L H P) {z z' : ℂ}
    (hz : z ∈ ball P (exp (-H))) (hz' : z' ∈ ball P (exp (-H))) :
    (p.move z).move z' = p'.move z' :=
  calc
    _ = p.move z' :=
      p.move_move (convex_ball ..) core.ball (loose hH h.near) hz hz'
    _ = (p.move p'.z).move z' :=
      (p.move_move (convex_ball ..) core.ball (loose hH h.near) (loose hH h.near') hz').symm
    _ = _ := by rw [h.move]

variable {u u' : ℂ → ℂ} {good : Set Circle} {perm : Circle → Equiv.Perm Z}
    {l : ℂ → Point A Z}

lemma refollow (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    (hp : NearbyMarkings H P p p') (hr : NearbyMarkings H R r r')
    (hu : AnalyticOnNhd ℂ u (closedBall 0 1))
    (hu' : AnalyticOnNhd ℂ u' (closedBall 0 1))
    (hc : ∀ t ∈ closedBall (0:ℂ) 1, Core L J (u t))
    (hd : ∀ t ∈ closedBall (0:ℂ) 1, u' t ∈ ball (u t) (exp (-J)))
    (h0 : u 0 ∈ ball R (exp (-H))) (h0' : u' 0 ∈ ball R (exp (-H)))
    (hb : ∀ t ∈ good, u t ∈ ball P (exp (-H)))
    (hb' : ∀ t ∈ good, u' t ∈ ball P (exp (-H)))
    (f : Following p r u good perm l) :
    Following p' r' u' good perm (fun t => (l t).move (u' t)) where
  coord t ht := (l t).move_z ((hc t ht).ball (hd t ht))
  flat t ht := by
    have hx : u t ∈ ball (u t) (exp (-J)) := mem_ball_self (Real.exp_pos _)
    have hl : (l t).z ∈ ball (u t) (exp (-J)) := by rwa [f.coord t ht]
    filter_upwards [f.flat t ht,
      (hu t ht).continuousAt.eventually (isOpen_ball.mem_nhds hx),
      (hu' t ht).continuousAt.eventually (isOpen_ball.mem_nhds (hd t ht))] with t' ht' h h'
    rw [ht', (l t).move_move (convex_ball ..) (hc t ht).ball hl h h',
      (l t).move_move (convex_ball ..) (hc t ht).ball hl (hd t ht) h']
  start := by rw [f.start, hr.via hH coreR h0 h0']
  exit t ht := by
    rw [f.exit t ht, Point.shift_move, hp.via hH core (hb t ht) (hb' t ht)]

end

variable {ι : Type} {w : ThermalScale ι} {V : ThermalReg w}

/-- Actual voyage, at one cloud index. -/
structure Leg (i : ι) (H K : ℝ) (p r : Point A (V i)) (z : ℂ) (m : Mask V)
    (u : ℂ → ℂ) (l : ℂ → Point A (V i)) : Prop
    extends Following p r u m.good (fun t => m.perm t i) l where
  center : u 0 = z
  analytic : AnalyticOnNhd ℂ u (closedBall 0 1)
  core : ∀ t ∈ closedBall (0:ℂ) 1, Core L K (u t)
  away : ∀ t ∈ closedBall (0:ℂ) 1, exp (-6 * H) ≤ dist (u t) p.z
  close : ∀ t ∈ m.good, dist (u t) p.z ≤ exp (-3 * H) / 4

lemma robust (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    {z : ℂ} (hz : z ∈ queried H P R) {p r : EndpointFamily A V}
    {m : Mask V} {u : ℂ → ℂ} (v : MarkedDisk H P p r z m u) :
    ∃ δ : ℝ, 0 < δ ∧ ∃ J : ℝ, ∀ᶠ i in w.U, ∀ p' r' z' (K : ℝ),
      NearbyMarkings H P (p i) p' → NearbyMarkings H R (r i) r' →
      z' ∈ queried H P R → z' ∈ ball z δ → J ≤ K →
      ∃ u' l', Leg i H K p' r' z' m u' l' := by
  obtain ⟨J, hJ, hc⟩ := compact_core
    ((isCompact_closedBall (0:ℂ) 1).image_of_continuousOn v.analytic.continuousOn)
    v.base.image_subset
  refine ⟨min (exp (-6 * H)) (exp (-(J+1))), lt_min (Real.exp_pos _) (Real.exp_pos _),
    J+1, ?_⟩
  filter_upwards [v.lifted] with i hi
  obtain ⟨l, hl⟩ := hi
  intro p' r' z' K hp hr hz' hd hK
  let u' (t : ℂ) := u t + (z' - z)
  have ha : AnalyticOnNhd ℂ u' (closedBall 0 1) := v.analytic.add analyticOnNhd_const
  have h0 : u' 0 = z' := by simp [u', v.start]
  rw [mem_ball, lt_min_iff] at hd
  have d (t) : dist (u' t) (u t) = dist z' z := by simp [u', dist_eq_norm]
  have close (t : Circle) (ht : t ∈ m.good) : dist (u' t) P ≤ 2 * exp (-4 * H) := by
    have h1 : exp (-6 * H) ≤ exp (-4 * H) := Real.exp_le_exp.mpr (by linarith)
    linarith only [dist_triangle (u' t) (u t) P, v.close t ht, d t, hd.1, h1]
  refine ⟨u', fun t => (l t).move (u' t), ⟨?_, h0, ha, ?_, ?_, ?_⟩⟩
  · apply refollow hH core coreR hp hr v.analytic ha
      (fun t ht => hc _ (mem_image_of_mem _ ht)) _ _ _ _ _ hl
    · intro t ht
      rw [mem_ball, d]
      exact hd.2.trans (Real.exp_lt_exp.mpr (by linarith))
    · rw [v.start]
      exact hz.1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · rw [h0]
      exact hz'.1.trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · intro t ht
      exact (v.close t ht).trans_lt (Real.exp_lt_exp.mpr (by linarith))
    · intro t ht
      rw [mem_ball]
      linarith only [close t ht, gap hH (-4*H) (-H) (by linarith), Real.exp_pos (-4*H)]
  · intro t ht
    exact ((hc _ (mem_image_of_mem _ ht)).near hJ ((d t).trans_le hd.2.le)).mono hK
  · intro t ht
    linarith only [v.away t ht, gap hH (-6*H) (-5*H) (by linarith),
      Real.exp_pos (-6*H), hd.1, d t, hp.near',
      dist_triangle (u t) (u' t) P, dist_comm (u' t) (u t),
      dist_triangle (u' t) p'.z P]
  · intro t ht
    linarith only [close t ht, gap hH (-6*H) (-3*H) (by linarith),
      gap hH (-4*H) (-3*H) (by linarith), Real.exp_pos (-3*H),
      dist_triangle_right (u' t) p'.z P, hp.near']

def ready (i : ι) (H K : ℝ) (p r : Point A (V i)) (b : ℝ) (menu : Finset (Mask V)) : Prop :=
  RadiusOK H b ∧ ∀ z : ℂ, dist z r.z = b → ∃ m ∈ menu, ∃ u l, Leg i H K p r z m u l

lemma side (hH : 4 ≤ H) (core : Core L H P) (coreR : Core L H R)
    {test : Mask V → Prop} {p r : EndpointFamily A V}
    (go : ∀ z : ℂ, dist z R ≤ exp (-2 * H) → exp (-3 * H) ≤ dist z P →
      ∃ m u, test m ∧ MarkedDisk H P p r z m u) :
    ∃ menu : Finset (Mask V), (∀ m ∈ menu, test m) ∧
      ∃ J : ℝ, ∀ᶠ i in w.U, ∀ p' r' (K : ℝ),
        NearbyMarkings H P (p i) p' → NearbyMarkings H R (r i) r' → J ≤ K →
        ∃ b, ready i H K p' r' b menu := by
  classical
  choose m u v using fun z : queried H P R => go z z.property.1 z.property.2
  choose δ hd J hj using fun z => robust hH core coreR z.property (v z).2
  obtain ⟨t, ht⟩ := (compact_queried H P R).elim_finite_subcover
    (fun z : queried H P R => ball (z:ℂ) (δ z)) (fun _ => isOpen_ball)
    (fun z hz => mem_iUnion.mpr ⟨⟨z,hz⟩, mem_ball_self (hd ⟨z,hz⟩)⟩)
  obtain ⟨M, hM⟩ := (t.image J).exists_le
  refine ⟨t.image m, ?_, M, ?_⟩
  · intro x hx
    obtain ⟨z, -, rfl⟩ := Finset.mem_image.mp hx
    exact (v z).1
  · filter_upwards [t.eventually_all.mpr (fun z _ => hj z)] with i hi
    intro p' r' K hp hr hk
    obtain ⟨b, hb, hq⟩ := circle hH P hr.near'
    refine ⟨b, hb, fun z' hz' => ?_⟩
    obtain ⟨z, hz, h⟩ := mem_iUnion₂.mp (ht (hq z' hz'))
    exact ⟨m z, Finset.mem_image_of_mem _ hz,
      hi z hz p' r' z' K hp hr (hq _ hz') h ((hM _ (Finset.mem_image_of_mem _ hz)).trans hk)⟩

section
variable {Z : Type} {p p' r r' : Point A Z}

lemma range_move (p : Point A Z) (x : ℂ) : range (p.move x).mark = range p.mark :=
  (A.monodromy (direct p.base (toU _ x))).symm.surjective.range_comp p.mark

lemma NearbyMarkings.range_eq (h : NearbyMarkings H P p p') : range p'.mark = range p.mark := by
  rw [← h.move, range_move]

lemma band_le [DecidableEq Z]
    (hp : range p'.mark = range p.mark) (hr : range r'.mark = range r.mark) :
    Meromorphic.Band p' r' ≤ Meromorphic.Band p r := by
  apply Submodule.span_mono
  rintro _ ⟨x, y, rfl⟩
  obtain ⟨x', hx⟩ := hp.subset (mem_range_self x)
  obtain ⟨y', hy⟩ := hr.subset (mem_range_self y)
  exact ⟨x', y', by rw [hx, hy]⟩

lemma range_following {u : ℂ → ℂ} {l : ℂ → Point A Z}
    {good : Set Circle} {perm : Circle → Equiv.Perm Z}
    (h : Following p r u good perm l)
    {t : ℂ} (ht : t ∈ closedBall (0:ℂ) 1) : range (l t).mark = range r.mark := by
  trans range (l 0).mark
  · refine (convex_closedBall ..).isPreconnected.induction₂
      (fun x y => range (l x).mark = range (l y).mark)
      ?_ (fun _ _ _ _ _ _ => Eq.trans) (fun _ _ _ _ => Eq.symm) ht (by simp)
    intro x hx
    apply eventually_nhdsWithin_of_eventually_nhds
    filter_upwards [h.flat x hx] with y hy
    rw [hy, range_move]
  · rw [h.start, range_move]
end

/-- Fixed-index geometric data, minus the return disks. -/
structure Setup {Z : Type} [DecidableEq Z] (H K : ℝ)
    (p q : Point A Z) (band : Band Z) (a b : ℝ) : Prop where
  height : 4 ≤ H
  depth : H+2 ≤ K
  xCore : Core L (H+1) p.z
  yCore : Core L (H+1) q.z
  one : 1 ∈ band
  xBand : Meromorphic.Band p p ≤ band
  yBand : Meromorphic.Band p q ≤ band
  aOK : RadiusOK H a
  bOK : RadiusOK H b

/-- Compactness and robustness give a robust finite menu,
and hence a *fixed* depth bound `K` for Cauchy arguments. -/
lemma geometry {Q : ℂ} {p q : EndpointFamily A V} {test : Bool → Mask V → Prop}
    (ports : Ports H P Q p q test) :
    ∃ menu : Bool → Finset (Mask V), (∀ b, ∀ m ∈ menu b, test b m) ∧
      ∃ K : ℝ, ∀ (p' q' : EndpointFamily A V) (band : ∀ i, Band (V i)),
        Drift H P p p' → Drift H Q q q' → BandOK p q band →
        ∀ᶠ i in w.U, ∃ a b, Setup H K (p' i) (q' i) (band i) a b ∧
          ready i H K (p' i) (p' i) a (menu false) ∧
          ready i H K (p' i) (q' i) b (menu true) := by
  obtain ⟨mx, okx, Jx, ex⟩ := side ports.height ports.coreX ports.coreX ports.fromX
  obtain ⟨my, oky, Jy, ey⟩ := side ports.height ports.coreX ports.coreY ports.fromY
  let K := max (H+2) (max Jx Jy)
  refine ⟨fun b => if b then my else mx, ?_, K, ?_⟩
  · rintro (_|_)
    · exact okx
    · exact oky
  intro p' q' band dp dq hb
  filter_upwards [ports.nearX, ports.nearY, dp.1, dq.1, dp.2, dq.2, hb, ex, ey] with
    i nx ny nx' ny' sx sy hb ex ey
  have hp : NearbyMarkings H P (p i) (p' i) := ⟨nx,nx',sx⟩
  have hq : NearbyMarkings H Q (q i) (q' i) := ⟨ny,ny',sy⟩
  obtain ⟨a, ha⟩ := ex _ _ K hp hp (le_max_of_le_right (le_max_left ..))
  obtain ⟨b, h⟩ := ey _ _ K hp hq (le_max_of_le_right (le_max_right ..))
  refine ⟨a, b, ?_, ha, h⟩
  exact ⟨ports.height, le_max_left ..,
    near_core ports.height ports.coreX nx', near_core ports.height ports.coreY ny',
    hb.1, (band_le hp.range_eq hp.range_eq).trans hb.2.1,
    (band_le hp.range_eq hq.range_eq).trans hb.2.2, ha.1, h.1⟩

end OAI.NumberTheory.Transcendence.Schanuel.Leakage.DiskCharts
