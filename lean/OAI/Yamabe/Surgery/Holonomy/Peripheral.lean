module

public import OAI.Yamabe.Surgery.Holonomy.PresentationData
public import OAI.Yamabe.Surgery.ArcTorus.TubeData
public import OAI.Yamabe.Surgery.ArcTorus.MeridianTwist
public import OAI.Yamabe.Surgery.CornerFrames
public import OAI.Yamabe.Surgery.ReferenceCoordinates
public import OAI.Yamabe.Surgery.Drilling.GlueCornerData
import OAI.Yamabe.Surgery.ArcTorus.Tube
import OAI.Yamabe.Surgery.Pants.CollarTopology
import OAI.Yamabe.Surgery.Drilling.GlueCoordinateChartIdentities
import Mathlib.Tactic.Group

/-!
# Peripheral relations of the two fillings

A flat system extending over a new tube has trivial holonomy around
its meridian. Comparing horizontal frames along successive arcs
gives the corresponding word relation for each torus.
-/

namespace OAI

noncomputable section

/-!
## Meridional and longitudinal comparison for the arc surgery

This is the bookkeeping part of the arc-word calculation, assuming the
frames on four coordinate segments. The geometric input from the exterior
frames and collars is supplied below.

Compare a frame `K` horizontal on a lift of the new tube with each segment
frame on its segment; their ratio is constant. At a junction where segment
frame H equals g * H' the ratio changes by multiplying by g on the right.

With coordinates `(p,t),(u,0)` and diamond radius d, use:

* upper meridional slice u=d−|p|, through t=1/4,
* lower slice u=−(d−|p|),
* longitude B segment at u=d,p=0 (t from 1/4 to 3/4),
* longitude A segment (t to 1+1/4).

In the lift of the new tube, use t−wind on top and t on bottom.
Thus to close the lift after walking around the diamond positively
(top p increasing), insert one positive longitude.
-/

open Set Filter

namespace Yamabe.Surgery.Holonomy

open DiscreteConnection

variable {G : Type} [Group G]

private theorem replotHor {X Y Z : Type} [TopologicalSpace Y] [TopologicalSpace Z]
    {A : X → X → G} {f : Y → X} {h : Y → G} {s : Set Y}
    (hh : Horizontal (pull A f) s h)
    {g : Z → X} {t : Set Z} (r : Z → Y)
    (hc : ContinuousOn r t) (hm : MapsTo r t s) (eq : EqOn (f ∘ r) g t) :
    Horizontal (pull A g) t (fun z => h (r z)) := by
  intro z hz
  filter_upwards [self_mem_nhdsWithin, hh.pull hc hm _ hz] with w hw hh'
  unfold pull
  rw [← eq hz, ← eq hw]
  exact hh'

private theorem ratio_step {k g h h' : G} (eq : h = g * h') :
    (k / h) * g = k / h' := by
  simp [eq, div_eq_mul_inv, mul_assoc]

namespace ArcWalk
open ArcTorus MeridianTwist

local notation "q" => (1 / 4 : ℝ)
local notation "inter" d : max => Icc (-d) d

private def point (p u t : ℝ) : Coord := ((p, t), u, 0)

variable {d w : ℝ}

private theorem hump_mem {p : ℝ} (hp : p ∈ inter d) :
    d - |p| ∈ Icc 0 d :=
  ⟨sub_nonneg_of_le (abs_le.mpr hp), sub_le_self _ (abs_nonneg _)⟩

private theorem hump_nonzero (hd : 0 < d) (p : ℝ) :
    p ≠ 0 ∨ 0 < d - |p| := by
  by_cases hp : p = 0
  · right
    simpa [hp]
  · left; exact hp

private def domain (w : ℝ) : Set (ℝ × ℝ × ℝ) :=
  Ioo (-w) w ×ˢ Ioo (-w) w ×ˢ univ

private def unwrap (w : ℝ) (x : ℝ × ℝ × ℝ) : Coord :=
  twist w (point x.1 x.2.1 x.2.2)

variable {A : Coord → Coord → G}

private theorem choose_frame (ha : Flat (pull A (twist w)) (tubeDomain w)) :
    ∃ k, Horizontal (pull A (unwrap w)) (domain w) k := by
  have h : Flat (pull A (unwrap w)) (domain w) := by
    let c (x : ℝ × ℝ × ℝ) := point x.1 x.2.1 x.2.2
    refine ha.pull (f := c) ?_ ?_
    · unfold c point
      fun_prop
    · intro x hx
      exact ⟨abs_lt.mpr hx.1, abs_lt.mpr hx.2.1⟩
  exact h.convex ((convex_Ioo ..).prod ((convex_Ioo ..).prod convex_univ))

private def up (w p u t : ℝ) : ℝ × ℝ × ℝ :=
  (p, u, t - wind w p u)

private theorem unwrap_up (w p u t : ℝ) :
    unwrap w (up w p u t) = point p u t := by
  simp [unwrap, up, twist, shift, point]

private theorem plus_one (p u t : ℝ) :
    point p u (t + 1) = point p u t := by
  simp [point]

private theorem domain_box (hw : d < w) {p u : ℝ}
    (hp : |p| ≤ d) (hu : |u| ≤ d) (t : ℝ) : (p, u, t) ∈ domain w :=
  ⟨abs_lt.mp (hp.trans_lt hw), abs_lt.mp (hu.trans_lt hw), trivial⟩

private theorem hump_le {p : ℝ} (hp : p ∈ inter d) : abs (d - |p|) ≤ d := by
  rw [abs_of_nonneg (hump_mem hp).1]
  exact (hump_mem hp).2

private theorem meridian (hd : 0 < d) (hw : d < w)
    {k : ℝ × ℝ × ℝ → G} (hk : Horizontal (pull A (unwrap w)) (domain w) k)
    {n s : ℝ → G}
    (hn : Horizontal (pull A (fun p => point p (d - |p|) q)) (inter d) n)
    (hs : Horizontal (pull A (fun p => point p (-(d - |p|)) q)) (inter d) s)
    {r l : G}
    (right : n d = r * s d) (left : s (-d) = l * n (-d)) :
    k (up w 0 d (q + 1)) / n 0 * r * l =
      k (up w 0 d q) / n 0 := by
  let above (t p : ℝ) := up w p (d - |p|) t
  let below (p : ℝ) := (p, -(d - |p|), q)
  have hw' := hd.trans hw
  have hh (t : ℝ) (ht : (t : UnitAddCircle) = ↑q) :
      Horizontal (pull A (fun p => point p (d - |p|) q)) (inter d)
        (fun p => k (above t p)) := by
    apply replotHor hk (above t)
    · intro p hp
      have h : ContinuousAt (fun p => wind w p (d - |p|)) p :=
        (wind_continuousAt hw' (z := (p, d - |p|)) (hump_nonzero hd p)).comp
          (f := fun p => (p, d - |p|)) (by fun_prop)
      unfold above up
      fun_prop
    · exact fun p hp => domain_box hw (abs_le.mpr hp) (hump_le hp) _
    · intro p _
      exact (unwrap_up ..).trans (by simp [point, ht])
  have hh' : Horizontal (pull A (fun p => point p (-(d - |p|)) q)) (inter d)
      (fun p => k (below p)) := by
    apply replotHor hk below
    · unfold below; fun_prop
    · intro p hp
      exact domain_box hw (abs_le.mpr hp) (by rw [abs_neg]; exact hump_le hp) _
    · intro p hp
      have h : (wind w p (-(d - |p|)) : UnitAddCircle) = 0 :=
        wind_zero hw' (.inl (le_trans (neg_nonpos.mpr (hump_mem hp).1) (abs_nonneg p)))
      simp only [Function.comp_apply, unwrap, twist, shift, below, point, h, add_zero]
  have hright : above (q + 1) d = below d := by
    simp [above, below, abs_of_pos hd, up, wind_of_nonpos, hd]
  have hleft : below (-d) = above q (-d) := by
    simp [above, below, abs_of_pos hd, up, wind_of_nonpos, not_lt.mpr hd.le]
  have hmid (t : ℝ) : above t 0 = up w 0 d t := by simp [above]
  have h0 : (0 : ℝ) ∈ inter d := ⟨neg_nonpos.mpr hd.le, hd.le⟩
  have h1 : -d ∈ inter d := left_mem_Icc.mpr (h0.1.trans h0.2)
  have h2 : d ∈ inter d := right_mem_Icc.mpr (h0.1.trans h0.2)
  rw [← hmid, (hh _ (by simp)).div_eq hn isPreconnected_Icc h0 h2,
    hright, ratio_step right, hh'.div_eq hs isPreconnected_Icc h2 h1, hleft, ratio_step left,
    (hh _ rfl).div_eq hn isPreconnected_Icc h1 h0, hmid]

/-- Horizontal walk around the lifted polygon forces the word. -/
private theorem relation (hd : 0 < d) (hw : d < w)
    (h : Flat (pull A (twist w)) (tubeDomain w))
    {n s a b : ℝ → G}
    (hn : Horizontal (pull A (fun p => point p (d - |p|) q)) (inter d) n)
    (hs : Horizontal (pull A (fun p => point p (-(d - |p|)) q)) (inter d) s)
    (ha : Horizontal (pull A (point 0 d)) (inter q) a)
    (hb : Horizontal (pull A (fun t => point 0 d (1 / 2 - t))) (inter q) b)
    {r l j i : G}
    (right : n d = r * s d) (left : s (-d) = l * n (-d))
    (meet : n 0 = a q)
    (finish : a q = j * b q)
    (start : b (-q) = i * a (-q)) :
    r * l * (j * i) = 1 := by
  obtain ⟨k, hk⟩ := choose_frame h
  let ua (t : ℝ) := up w 0 d (t + 1)
  let ub (t : ℝ) := up w 0 d (1 / 2 - t)
  have hdom (t : ℝ) : up w 0 d t ∈ domain w :=
    domain_box hw (by simpa using hd.le) (by rw [abs_of_pos hd]) _
  have hh : Horizontal (pull A (point 0 d)) (inter q) (fun t => k (ua t)) := by
    refine replotHor hk ua ?_ (fun _ _ => hdom _) ?_
    · unfold ua up; fun_prop
    · exact fun t _ => (unwrap_up ..).trans (plus_one ..)
  have hh' : Horizontal (pull A (fun t => point 0 d (1 / 2 - t))) (inter q)
      (fun t => k (ub t)) := by
    refine replotHor hk ub ?_ (fun _ _ => hdom _) ?_
    · unfold ub up; fun_prop
    · exact fun t _ => unwrap_up ..
  have ub_finish : up w 0 d q = ub q := by unfold ub; norm_num
  have ub_start : ub (-q) = ua (-q) := by unfold ub ua; norm_num
  have h1 : -q ∈ inter q := by norm_num
  have h2 : q ∈ inter q := by norm_num
  apply mul_left_cancel (a := k (up w 0 d (q + 1)) / n 0)
  rw [← mul_assoc, ← mul_assoc _ r, meridian hd hw hk hn hs right left, mul_one,
    ← mul_assoc, ub_finish, meet, ratio_step finish, hh'.div_eq hb isPreconnected_Icc h2 h1,
    ub_start, ratio_step start, hh.div_eq ha isPreconnected_Icc h1 h2]

end ArcWalk

end Yamabe.Surgery.Holonomy

/-!
## The arc relation from the exterior frames

The horizontal walk uses four frames as in `ArcWalk`:

* `north` along the top of the meridian diamond at the join;
* `south` along the bottom;
* `longA`, `longB` along the first seam collar in each of the two blocks.

The latter two use the exterior front+cuff or cuff+front frames; near the
joins the comparison to the double-cuff frames (with the correct real
angle lifts on front) reads off the transition. Between north and south
we compare across the slit, on one side using near 1/2 and on the other
near −1/2.

`arc_relation` deduces the arc word from flatness over the twisted tube.
-/

namespace Yamabe.Surgery.Holonomy
namespace Join

open Pants DiscreteConnection ArcTorus Set Filter Topology ArcWalk

local notation "H" => (1 / 2 : ℝ)
local notation "Q" => (1 / 4 : ℝ)

private def angle (p : ℝ) : ℝ := H + dev p 0

private theorem angle_zero : angle 0 = H := by simp [angle, dev]

private theorem angle_continuous : Continuous angle := by
  unfold angle dev
  exact continuous_const.add ((continuous_id'.div_const _).arsinh.div_const _)

private theorem angle_strict : StrictMono angle :=
  fun _ _ h => add_lt_add_right (div_lt_div_of_pos_right
    (Real.arsinh_lt_arsinh.mpr (div_lt_div_of_pos_right h
      (Real.sqrt_pos.2 (by nlinarith [Klein.C_pos])))) Klein.C_pos) _

private structure Small (d : ℝ) : Prop where
  pos : 0 < d
  tiny : d < radius
  left : |-angle (-d)| < H
  right : |-angle d + 1| < H

private theorem exists_small : ∃ d, Small d := by
  have : ∀ᶠ d in 𝓝[>] (0 : ℝ), Small d := by
    have h1 := (angle_continuous.comp continuous_neg).continuousAt
      (x := (0 : ℝ))
    have h2 := angle_continuous.continuousAt (x := (0 : ℝ))
    filter_upwards [self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds tube_spec.pos),
      mem_nhdsWithin_of_mem_nhds (h1 (lt_mem_nhds (a := -H)
        (by simp [angle_zero]))),
      mem_nhdsWithin_of_mem_nhds (h2 (gt_mem_nhds (a := 1 + H)
        (by rw [angle_zero]; norm_num)))]
      with d (hd : 0 < d) hd' (hl : -H < angle (-d)) (hr : angle d < 1 + H)
    refine ⟨hd, hd', abs_lt.mpr ?_, abs_lt.mpr ?_⟩
    · have := angle_strict (neg_lt_zero.mpr hd)
      constructor <;> linarith [angle_zero]
    · constructor <;> linarith [angle_strict hd, angle_zero]
  exact this.exists

private def seamPath (t : ℝ) := seamChart 0 (0, t)

private theorem seamPath_domain {t : ℝ} (ht : t ∈ Icc (-Q) Q) : (0, t) ∈ seamDomain :=
  mem_seamDomain (by simpa using Klein.width_pos) (abs_le.mpr ht)

private theorem seamPath_continuous : ContinuousOn seamPath (Icc (-Q) Q) := by
  intro t ht
  exact ((continuousAt_seamChart 0 (seamPath_domain ht)).comp (f := fun t => (0, t))
    (continuousAt_const.prodMk continuousAt_id)).continuousWithinAt

private theorem seamPath_front {t : ℝ} (ht : t ∈ Icc (-Q) Q) : seamPath t ∈ front :=
  ⟨(seamChart_core 0 (seamPath_domain ht)).mpr (abs_le.mpr ht),
    (seamChart_front 0 (seamPath_domain ht)).mpr le_rfl⟩

private theorem seamPath_finish :
    seamPath Q = cuffL 2 (0, H) := by
  apply (seamChart_eq_cuff_finish 0 (x := (0, H)) (seamPath_domain (by norm_num))
    (by simpa using Klein.width_pos)).mpr
  constructor
  · exact ((Klein.bd_eq_zero ..).mpr rfl).symm
  · have he : mark (0 - 1) = -Q := by rw [mark, ite_eq_right (by decide), ite_eq_right (by decide)]
    rw [he]
    apply congrArg ((↑) : ℝ → UnitAddCircle)
    norm_num [dev]

private theorem seamPath_start :
    seamPath (-Q) = cuffL 1 (0, -H) := by
  apply (seamChart_eq_cuff_start 0 (x := (0, (-H : ℝ))) (seamPath_domain (by norm_num))
    (by simpa using Klein.width_pos)).mpr
  constructor
  · exact ((Klein.bd_eq_zero ..).mpr (neg_neg _)).symm
  · have he : mark (0 + 1) = Q := by rw [mark, ite_eq_right (by decide), ite_eq_left (by decide)]
    rw [he]
    apply congrArg ((↑) : ℝ → UnitAddCircle)
    norm_num [dev]

variable {G : Type} [Group G] {A : blockManifold → blockManifold → G} {S : Set blockManifold} (L : PathRelations A S)

private abbrev N : Sector := ⟨⟨false, 2⟩, 0⟩
private abbrev M : Sector := ⟨⟨false, 0⟩, 2⟩

private def north (d p : ℝ) := L.cornerSection N ((0, angle p), d - |p|, 0)
private def south (d p : ℝ) := L.cornerSection M ((d - |p|, 0), 0, -angle p)
private def longA (d t : ℝ) := L.secondSection ⟨false, 0⟩ (seamPath t, d, 0)
private def longB (d t : ℝ) := L.firstSection ⟨true, 0⟩ ((d, 0), seamPath t)

/-- Replot a horizontal frame over a path of old tube coordinates, supplying
the exterior membership from puncturedness. -/
private theorem hor (good : MapsTo tube (zone \ axis) S)
    {X : Type} [TopologicalSpace X] {f : X → blockManifold} {P : Set X}
    {h : X → G} (hh : Horizontal (pull A f) (P ∩ f ⁻¹' S) h)
    (r : ℝ → X) {c : ℝ → Coord} {I : Set ℝ}
    (hc : ContinuousOn r I)
    (hm : ∀ t ∈ I, c t ∈ zone \ axis ∧ r t ∈ P ∧ tube (c t) = f (r t)) :
    Horizontal (pull (pull A tube) c) I (fun t => h (r t)) := by
  change Horizontal (pull A (tube ∘ c)) _ _
  apply replotHor hh r hc
  · intro t ht
    obtain ⟨hz, hp, he⟩ := hm t ht
    exact ⟨hp, mem_preimage.mpr (he ▸ good hz)⟩
  · exact fun t ht => (hm t ht).2.2.symm

private theorem strip_zero (a : ℝ) : (0, a) ∈ strip := ⟨le_rfl, Klein.width_pos⟩

variable {d : ℝ}

section
variable (hd : Small d)
include hd

private theorem small_d : |d| < radius := by rw [abs_of_pos hd.pos]; exact hd.tiny

private theorem strip_d : (d, 0) ∈ strip := ⟨hd.pos.le, hd.tiny.trans tube_spec.small⟩

private theorem zone_long (t : ℝ) : point 0 d t ∈ zone \ axis :=
  ⟨⟨by simpa [point] using tube_spec.pos, small_d hd⟩, fun hz => hd.pos.ne' hz.2⟩

private theorem hump {p : ℝ} (hp : p ∈ Icc (-d) d) :
    |p| < radius ∧ abs (d - |p|) < radius ∧ (d - |p|, 0) ∈ strip := by
  obtain ⟨lo, hi⟩ := hump_mem hp
  exact ⟨(abs_le.mpr hp).trans_lt hd.tiny,
    by rw [abs_of_nonneg lo]; exact hi.trans_lt hd.tiny,
    lo, hi.trans_lt (strip_d hd).2⟩

variable (good : MapsTo tube (zone \ axis) S)
include good

private theorem north_hor :
    Horizontal (pull (pull A tube) (fun p => point p (d - |p|) Q)) (Icc (-d) d)
      (north L d) := by
  apply hor good (L.cornerSection_hor N) (fun p => ((0, angle p), d - |p|, 0))
  · have := angle_continuous
    fun_prop
  · intro p hp
    obtain ⟨hp', hu, hs⟩ := hump hd hp
    refine ⟨⟨⟨hp', hu⟩, ?_⟩, ⟨strip_zero _, hs⟩, ?_⟩
    · intro hz
      exact ((hump_nonzero hd.pos p).resolve_left (not_not.mpr hz.1)).ne' hz.2
    · simpa [cornerMap, point, angle] using tube_spec.north hp' hu 0

private theorem south_hor :
    Horizontal (pull (pull A tube) (fun p => point p (-(d - |p|)) Q)) (Icc (-d) d)
      (south L d) := by
  apply hor good (L.cornerSection_hor M) (fun p => ((d - |p|, 0), 0, -angle p))
  · have := angle_continuous
    fun_prop
  · intro p hp
    obtain ⟨hp', hu, hs⟩ := hump hd hp
    have hu' : |-(d - |p|)| < radius := by rwa [abs_neg]
    refine ⟨⟨⟨hp', hu'⟩, ?_⟩, ⟨hs, strip_zero _⟩, ?_⟩
    · intro hz
      exact ((hump_nonzero hd.pos p).resolve_left (not_not.mpr hz.1)).ne'
        (neg_eq_zero.mp hz.2)
    · simpa [cornerMap, point, angle] using tube_spec.north_other hp' hu' 0

private theorem longA_hor :
    Horizontal (pull (pull A tube) (point 0 d)) (Icc (-Q) Q) (longA L d) := by
  apply hor good (L.secondSection_hor ⟨false, 0⟩) (fun t => (seamPath t, d, 0))
    (seamPath_continuous.prodMk continuousOn_const)
  intro t ht
  refine ⟨zone_long hd _, ⟨seamPath_front ht, strip_d hd⟩, ?_⟩
  have hp : |(0 : ℝ)| < radius := by simpa using tube_spec.pos
  have h := tube_spec.tube_toTubeCoordinates false (z := ((0, t), d, 0)) hp (small_d hd)
    ((abs_le.mpr ht).trans (le_add_of_nonneg_right tube_spec.pos.le))
  simp only [secondCollarMap, AddCircle.coe_zero]
  exact h

private theorem longB_hor :
    Horizontal (pull (pull A tube) (fun t => point 0 d (H - t))) (Icc (-Q) Q)
      (longB L d) := by
  apply hor good (L.firstSection_hor ⟨true, 0⟩) (fun t => ((d, 0), seamPath t))
    (continuousOn_const.prodMk seamPath_continuous)
  intro t ht
  refine ⟨zone_long hd _, ⟨strip_d hd, seamPath_front ht⟩, ?_⟩
  have hp : |(0 : ℝ)| < radius := by simpa using tube_spec.pos
  have h := tube_spec.tube_toTubeCoordinates true (z := ((0, t), d, 0)) hp (small_d hd)
    ((abs_le.mpr ht).trans (le_add_of_nonneg_right tube_spec.pos.le))
  simp only [toTubeCoordinates, neg_zero] at h
  simp only [firstCollarMap, AddCircle.coe_zero]
  exact h

end

/-! ### Crossing the slit -/

private theorem cross (b : ℝ) (hb : |b| < H)
    (mem : cornerMap M ((0, 0), 0, b) ∈ S) :
    L.cornerSection M ((0, 0), 0, b) = L.seam ⟨false, 0⟩ * L.cornerSection N ((0, -b), 0, 0) := by
  have arr : arrival M 0 0 b = ((0, -b), 0, 0) := by
    have hs : (M).edge.sign = -1 := rfl
    have ht : (M).edge.twist (M).cuff = 0 := rfl
    have hδ : (M).edge.shift (M).cuff = 0 := rfl
    simp [arrival, hs, ht, hδ]
  have hj : L.jump M = L.seam ⟨false, 0⟩ := by
    rw [Weights.jump, ite_eq_right (by decide), mul_one]
  rw [L.cornerSection_jump M 0 0 b ⟨le_rfl, by norm_num [Seam.rotLo]⟩ (fun _ => hb) mem, hj, arr]
  rfl

private theorem cross_mem (good : MapsTo tube (zone \ axis) S)
    {p : ℝ} (hp : |p| < radius) (hne : p ≠ 0) :
    cornerMap M ((0, 0), 0, -angle p) ∈ S := by
  have hz : |(0 : ℝ)| < radius := by simpa using tube_spec.pos
  have h := good (x := point p 0 Q) ⟨⟨hp, hz⟩, fun h => hne h.1⟩
  unfold point at h
  rw [tube_spec.north_other hp hz] at h
  simpa [cornerMap, angle] using h

private theorem left (hd : Small d) (good : MapsTo tube (zone \ axis) S) :
    south L d (-d) = L.seam ⟨false, 0⟩ * north L d (-d) := by
  unfold south north
  rw [abs_neg, abs_of_pos hd.pos, sub_self, cross L _ hd.left, neg_neg]
  exact cross_mem good (by rw [abs_neg]; exact small_d hd) (neg_lt_zero.mpr hd.pos).ne

private theorem right (hd : Small d) (good : MapsTo tube (zone \ axis) S) :
    north L d d =
      (L.first ⟨false, 2⟩ * (L.seam ⟨false, 0⟩)⁻¹ * L.second ⟨false, 2⟩) *
        south L d d := by
  have mem := cross_mem good (small_d hd) hd.pos.ne'
  have h := cross L _ hd.right (by simpa [cornerMap] using mem)
  have p1 : L.cornerSection M ((0, 0), 0, -angle d + 1) = L.second ⟨false, 2⟩ * south L d d := by
    simpa [south, abs_of_pos hd.pos] using L.cornerSection_period M 0 0 0 (-angle d) 0 1
  have p2 : north L d d = L.first ⟨false, 2⟩ * L.cornerSection N ((0, -(-angle d + 1)), 0, 0) := by
    have hh := L.cornerSection_period N 0 (-(-angle d + 1)) 0 0 1 0
    rw [show -(-angle d + 1) + (1 : ℤ) = angle d by push_cast; ring] at hh
    simpa [north, abs_of_pos hd.pos] using hh
  rw [p2, mul_assoc, ← p1, h]
  group

/-! ### Crossing at the joins -/

private abbrev I : Sector := ⟨⟨false, 1⟩, 0⟩
private abbrev T : Sector := ⟨⟨true, 0⟩, 2⟩
private abbrev U : Sector := ⟨⟨true, 0⟩, 1⟩

private theorem front2 : |H + mark 2| ≤ Q := by
  rw [mark, ite_eq_right (by decide), ite_eq_right (by decide)]
  norm_num

private theorem front1 : |-H + mark 1| ≤ Q := by
  rw [mark, ite_eq_right (by decide), ite_eq_left (by decide)]
  norm_num

private theorem finishA :
    longA L d Q = L.cornerSection N ((0, H), d, 0) := by
  rw [longA, seamPath_finish, L.cornerSection_eq_secondSection N (0, H) (d, 0) front2]

private theorem meet :
    north L d 0 = longA L d Q := by rw [north, angle_zero, finishA, abs_zero, sub_zero]

private theorem turn (hd : Small d)
    (s : Sector) (a : ℝ) (hs : s.edge.sign = 1) (hδ : s.edge.shift s.cuff = 0) :
    L.cornerSection s ((0, a), d, 0) = L.jump s * L.cornerSection s.next ((d, 0), 0, -a) := by
  have hrot : d ≤ Seam.rotLo := (hd.tiny.trans tube_spec.rot).le
  have hb : slit s = true → |(0 : ℝ)| < H := by intro; norm_num
  rw [L.cornerSection_jump _ _ _ _ ⟨hd.pos.le, hrot⟩ hb (L.cornerSection_mem _ _ _ _ ⟨hd.pos, hrot⟩ hb)]
  simp [arrival, hs, hδ]

private theorem finish (hd : Small d) :
    longA L d Q = (L.seam ⟨false, 2⟩ * (L.second ⟨true, 2⟩)⁻¹) * longB L d Q := by
  have hj : L.jump N = L.seam ⟨false, 2⟩ := by
    rw [Weights.jump, ite_eq_right (by decide), mul_one]
  have hb : longB L d Q = L.cornerSection T ((d, 0), 0, H) := by
    rw [longB, seamPath_finish, L.cornerSection_eq_firstSection T (d, 0) (0, H) front2]
  have he : L.cornerSection T ((d, 0), 0, H) = L.second ⟨true, 2⟩ * L.cornerSection T ((d, 0), 0, -H) := by
    have h := L.cornerSection_period T d 0 0 (-H) 0 1
    norm_num at h
    exact h
  rw [finishA, turn L hd N H rfl rfl, hj, hb, he, mul_assoc, inv_mul_cancel_left]
  rfl

private theorem start (hd : Small d) :
    longB L d (-Q) = (L.second ⟨true, 1⟩)⁻¹ * longA L d (-Q) := by
  have hj : L.jump I = 1 := by
    rw [Weights.jump, ite_eq_right (by decide), mul_one]
    exact L.tree
  have ha : longA L d (-Q) = L.cornerSection I ((0, -H), d, 0) := by
    rw [longA, seamPath_start, L.cornerSection_eq_secondSection I (0, -H) (d, 0) front1]
  have hb : longB L d (-Q) = L.cornerSection U ((d, 0), 0, -H) := by
    rw [longB, seamPath_start, L.cornerSection_eq_firstSection U (d, 0) (0, -H) front1]
  rw [ha, turn L hd I (-H) rfl rfl, hj, neg_neg, one_mul, hb, eq_inv_mul_iff_mul_eq]
  have h := L.cornerSection_period U d 0 0 (-H) 0 1
  norm_num at h
  exact h.symm

/-- ArcTorus word `cXfxyi`. Here `S` contains the punctured tube and
the flat system extends under the twist marking. -/
public theorem arc_relation (good : MapsTo tube (zone \ axis) S)
    (h : Flat (pull A (tube ∘ MeridianTwist.twist radius)) zone) :
    L.first ⟨false, 2⟩ * (L.seam ⟨false, 0⟩)⁻¹ * L.second ⟨false, 2⟩ * L.seam ⟨false, 0⟩ *
      L.seam ⟨false, 2⟩ * L.second ⟨true, 0⟩ = 1 := by
  obtain ⟨δ, hd⟩ := exists_small
  have pants : L.second ⟨true, 0⟩ = (L.second ⟨true, 2⟩)⁻¹ * (L.second ⟨true, 1⟩)⁻¹ := by
    rw [← mul_inv_rev, eq_inv_iff_mul_eq_one, ← mul_assoc]
    exact L.second_mul true
  rw [pants, mul_assoc, ← mul_assoc (L.seam ⟨false, 2⟩)]
  exact ArcWalk.relation hd.pos hd.tiny (A := pull A tube) h
    (north_hor L hd good) (south_hor L hd good)
    (longA_hor L hd good) (longB_hor L hd good)
    (right L hd good) (left L hd good) (meet L) (finish L hd) (start L hd)

end Join
end Yamabe.Surgery.Holonomy

/-!
## The exceptional-corner relation from the frame relations

The meridian of the new cap spells the corner word.

Use angle `t` along this meridian; after twist and coordinate change
its lifts are
`(normal angle = p t/2, c angle = s t, f angle = −p t/2)`.
For `p t = k + x` we use the half-deck to replace `p t` by `x` in those
normal and f angles. Now `x` from 0 to 1 goes through just two sectors
and then turns the corner back into the first sector with matching
lifted angles (`k` updated by one).

Ratio comparison as in the arc calculation gives the word.
The assumption on the twisted tube is exactly as there: the
flat system pulls back as a flat system across the axis.
-/

namespace Yamabe.Surgery.Holonomy.Quarter

open DiscreteConnection TorusCap Drilling Set

local notation "𝕋" => UnitAddCircle

private def z (r t : ℝ) : ℂ :=
  r * (AddCircle.toCircle (t : 𝕋) : ℂ)

private theorem norm_z {r : ℝ} (hr : 0 < r) (t : ℝ) : ‖z r t‖ = r := by simp [z, abs_of_pos hr]

private theorem continuous_z (r : ℝ) : Continuous (z r) := by
  unfold z
  fun_prop

variable (j : ℕ)

private def α (k : ℕ) (x : ℝ) := (11 * j + 4 : ℝ) * ((k + x) / (8 * j + 3 : ℝ))
private def β (x : ℝ) := -(x / 2)
private def p (r x : ℝ) := r * Real.cos (Real.pi * x)
private def q (r x : ℝ) := r * Real.sin (Real.pi * x)
private def mer (r : ℝ) (k : ℕ) (x : ℝ) := z r ((k + x) / (8 * j + 3 : ℝ))

/-- The twisted tube at angle coordinates zero. -/
private def disk (z : ℂ) : blockManifold :=
  capped 1 exceptionalChart.raw (cornerTwist j (z, 0, 0))

private theorem disk_mer {r : ℝ} (hr : 0 < r) (hr' : r < exceptionalChart.width)
    (k : ℕ) (x : ℝ) :
    disk j (mer j r k x) =
      exceptionalChart ((p r x, (α j k x : 𝕋)), q r x, (β x : 𝕋)) := by
  let t := ((k : ℝ) + x) / (8 * j + 3 : ℝ)
  let a := x / 2 - t
  let b := j • t
  have ht' : (8 * j + 3 : ℝ) * t = k + x :=
    mul_div_cancel₀ _ (by positivity)
  have hc : ((k : ℝ) : 𝕋) = 0 := by
    rw [← nsmul_one, AddCircle.coe_nsmul, AddCircle.coe_period, smul_zero]
  have ha : (2 : ℕ) • a = (8 * j + 1) • t - k := by
    unfold a
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination -ht'
  have hc' : (8 : ℕ) • a - (21 : ℕ) • b = α j k x - (4 : ℕ) • (k : ℝ) := by
    change _ = (11 * j + 4 : ℝ) * t - _
    unfold a b
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination -4 * ht'
  have hf : -((3 : ℕ) • a) + (8 : ℕ) • b = β x + k := by
    unfold a b β
    simp only [nsmul_eq_mul]
    push_cast
    linear_combination ht'
  have ht : cornerTwist j (mer j r k x, 0, 0) = doubleAngle (z r t, a, b) := by
    have h2 : (2 : ℕ) • (a : 𝕋) = (8 * j + 1) • (t : 𝕋) := by
      rw [← AddCircle.coe_nsmul, ha, AddCircle.coe_sub, hc, sub_zero, AddCircle.coe_nsmul]
    simp only [cornerTwist, mer, z, zero_add, doubleAngle, DiskBundle.arg_mul_toCircle _ hr,
      h2, b, AddCircle.coe_nsmul]
    rfl
  have hb : halfBack 1 (z r t, a, b) = (z r (x / 2), (α j k x : 𝕋), (β x : 𝕋)) := by
    simp only [halfBack, Complex.ofReal_one, one_mul]
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · dsimp
      unfold z
      rw [show x / 2 = a + t by simp [a], AddCircle.coe_add,
        AddCircle.toCircle_add, Circle.coe_mul]
      ring
    · dsimp only
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_nsmul, ← AddCircle.coe_sub, hc',
        AddCircle.coe_sub, AddCircle.coe_nsmul, hc, smul_zero, sub_zero]
    · dsimp only
      rw [← AddCircle.coe_nsmul, ← AddCircle.coe_neg, ← AddCircle.coe_nsmul,
        ← AddCircle.coe_add, hf,
        AddCircle.coe_add, hc, add_zero]
  rw [disk, ht, exceptionalChart.cornerChart.capped_doubleAngle, hb]
  · unfold ExceptionalChart.raw
    simp only [Function.comp_apply, rectangularCoordinates, z, Complex.re_ofReal_mul, Complex.im_ofReal_mul,
      AddCircle.toCircle_apply_mk, div_one, Circle.coe_exp, Complex.exp_ofReal_mul_I_re,
      Complex.exp_ofReal_mul_I_im]
    rw [show 2 * Real.pi * (x / 2) = Real.pi * x by ring]
    rfl
  · rw [hb, norm_z hr]
    exact hr'

private abbrev N : Sector := ⟨⟨false, 2⟩, 2⟩
private abbrev S : Sector := ⟨⟨true, 2⟩, 2⟩

private def above (r : ℝ) (k : ℕ) (x : ℝ) :=
  ((p r x, α j k x), q r x, β x)

private def below (r : ℝ) (k : ℕ) (x : ℝ) :=
  ((q r x, β x), -p r x, -α j k x)

private theorem dev (x : CornerCoord) :
    (DevelopedSector.base S).develop x = (x.2, -x.1) := by
  have f : S.frame.a = 0 ∧ S.frame.b = 1 ∧ S.frame.c = -1 ∧ S.frame.d = 0 ∧
      S.frame.sign = 1 := by decide
  simp [DevelopedSector.develop, DevelopedSector.sector, Sector.Frame.act, f]
  rfl

private structure Small (r : ℝ) : Prop where
  pos : 0 < r
  box : r < exceptionalChart.width
  rot : r ≤ Seam.rotLo

local notation "H" => (1 / 2 : ℝ)

private theorem q_nn {r x : ℝ} (hr : 0 < r) (hl : 0 ≤ x) (hu : x ≤ 1) : 0 ≤ q r x :=
  mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi
    (mul_nonneg Real.pi_pos.le hl) (mul_le_of_le_one_right Real.pi_pos.le hu))

section

variable {r : ℝ} (hr : Small r) (k : ℕ)
include hr

private theorem p_small (x : ℝ) : |p r x| < exceptionalChart.width := by
  rw [p, abs_mul, abs_of_pos hr.pos]
  exact (mul_le_of_le_one_right hr.pos.le (Real.abs_cos_le_one _)).trans_lt hr.box

private theorem q_small (x : ℝ) : |q r x| < exceptionalChart.width := by
  rw [q, abs_mul, abs_of_pos hr.pos]
  exact (mul_le_of_le_one_right hr.pos.le (Real.abs_sin_le_one _)).trans_lt hr.box

private theorem above_domain (x : ℝ) (hx : x ∈ Icc 0 H) :
    above j r k x ∈ strip ×ˢ strip := by
  have hp : 0 ≤ p r x := by
    have hu : Real.pi * x ≤ Real.pi * H :=
      mul_le_mul_of_nonneg_left hx.2 Real.pi_pos.le
    exact mul_nonneg hr.pos.le (Real.cos_nonneg_of_neg_pi_div_two_le_of_le
      ((by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 0).trans
        (mul_nonneg Real.pi_pos.le hx.1)) (by linarith))
  exact ⟨⟨hp, (abs_lt.mp (p_small hr x)).2.trans_le exceptionalChart_width_le⟩,
    q_nn hr.pos hx.1 (hx.2.trans (by norm_num)),
    (abs_lt.mp (q_small hr x)).2.trans_le exceptionalChart_width_le⟩

private theorem below_domain (x : ℝ) (hx : x ∈ Icc H 1) :
    below j r k x ∈ strip ×ˢ strip := by
  have hp : p r x ≤ 0 := by
    have hl : Real.pi * H ≤ Real.pi * x :=
      mul_le_mul_of_nonneg_left hx.1 Real.pi_pos.le
    have hu : Real.pi * x ≤ Real.pi := mul_le_of_le_one_right Real.pi_pos.le hx.2
    exact mul_nonpos_of_nonneg_of_nonpos hr.pos.le
      (Real.cos_nonpos_of_pi_div_two_le_of_le (by linarith) (by linarith [Real.pi_pos]))
  exact ⟨⟨q_nn hr.pos (le_trans (by norm_num) hx.1) hx.2,
      (abs_lt.mp (q_small hr x)).2.trans_le exceptionalChart_width_le⟩,
    neg_nonneg.mpr hp,
    (neg_lt.mp (abs_lt.mp (p_small hr x)).1).trans_le exceptionalChart_width_le⟩

private theorem above_map (x : ℝ) :
    cornerMap N (above j r k x) = disk j (mer j r k x) := by
  rw [disk_mer j hr.pos hr.box, exceptionalChart_apply]
  rfl

private theorem below_map (x : ℝ) :
    cornerMap S (below j r k x) = disk j (mer j r k x) := by
  rw [disk_mer j hr.pos hr.box,
    exceptionalChart_apply_all (p := DevelopedSector.base S) (by decide) ⟨p_small hr x, q_small hr x⟩, dev]
  simp only [cornerMap, below, AddCircle.coe_neg]
  rfl

end

variable {G : Type} [Group G] {A : blockManifold → blockManifold → G} {ext : Set blockManifold}
    (L : PathRelations A ext) {r : ℝ}

section

variable (hr : Small r)
include hr

private theorem cross (s : Sector) (a b : ℝ)
    (hs : slit s = false) (hj : L.jump s = L.seam s.edge) :
    L.cornerSection s ((0, a), r, b) = L.seam s.edge * L.cornerSection s.next (arrival s a r b) := by
  have hb : slit s = true → |b| < 1 / 2 := by simp [hs]
  rw [L.cornerSection_jump _ _ _ _ ⟨hr.pos.le, hr.rot⟩ hb
    (L.cornerSection_mem _ _ _ _ ⟨hr.pos, hr.rot⟩ hb), hj]

private theorem turn (k : ℕ) :
    L.cornerSection N (above j r k H) = L.seam N.edge * L.cornerSection S (below j r k H) := by
  have ha : p r H = 0 := by rw [p, mul_one_div, Real.cos_pi_div_two, mul_zero]
  have hb : q r H = r := by rw [q, mul_one_div, Real.sin_pi_div_two, mul_one]
  have hj : L.jump N = L.seam N.edge := by rw [Weights.jump, ite_eq_right (by decide), mul_one]
  have he : arrival N (α j k H) r (β H) = below j r k H := by
    rw [below, ha, hb]
    rw [arrival, show N.edge.sign = 1 from rfl,
      show N.edge.twist N.cuff = 0 from rfl, show N.edge.shift N.cuff = 0 from rfl]
    simp
  rw [above, ha, hb, cross L hr N _ _ (by decide) hj, he]
  rfl

private theorem repeat_turn (k : ℕ) :
    L.cornerSection S (below j r k 1) = L.seam S.edge * L.cornerSection N (above j r (k + 1) 0) := by
  have ha : -p r 1 = r := by simp [p]
  have hb : q r 1 = 0 := by simp [q]
  have hj : L.jump S = L.seam S.edge := by rw [Weights.jump, ite_eq_right (by decide), mul_one]
  have he : arrival S (β 1) r (-α j k 1) = above j r (k + 1) 0 := by
    rw [arrival, show S.edge.sign = -1 from rfl,
      show S.edge.twist S.cuff = 0 from rfl, show S.edge.shift S.cuff = H from rfl]
    simp [above, p, q, α, β]
  rw [below, ha, hb, cross L hr S _ _ (by decide) hj, he]
  rfl

end

private theorem step (hr : Small r)
    (mem : ∀ k x, disk j (mer j r k x) ∈ ext)
    (K : ℂ → G) (hK : Horizontal (pull A (disk j)) (Metric.closedBall 0 r) K)
    (k : ℕ) :
    K (mer j r k 0) / L.cornerSection N (above j r k 0) * (L.seam N.edge * L.seam S.edge) =
      K (mer j r (k + 1) 0) / L.cornerSection N (above j r (k + 1) 0) := by
  have m (s : Set ℝ) : Horizontal (pull A (disk j ∘ mer j r k)) s (fun x => K (mer j r k x)) := by
    have hc : Continuous (mer j r k) := (continuous_z _).comp (by fun_prop)
    apply hK.pull hc.continuousOn
    intro x _
    rw [Metric.mem_closedBall, dist_zero_right, mer, norm_z hr.pos]
  have n : Horizontal (pull A (disk j ∘ mer j r k)) (Icc 0 H)
      (fun x => L.cornerSection N (above j r k x)) := by
    apply replotHor (L.cornerSection_hor N) (above j r k)
    · unfold above p α q β
      fun_prop
    · exact fun x hx => ⟨above_domain j hr k x hx,
        mem_preimage.mpr (by rw [above_map j hr]; exact mem k x)⟩
    · exact fun x _ => above_map j hr k x
  have s : Horizontal (pull A (disk j ∘ mer j r k)) (Icc H 1)
      (fun x => L.cornerSection S (below j r k x)) := by
    apply replotHor (L.cornerSection_hor S) (below j r k)
    · unfold below p α q β
      fun_prop
    · exact fun x hx => ⟨below_domain j hr k x hx,
        mem_preimage.mpr (by rw [below_map j hr]; exact mem k x)⟩
    · exact fun x _ => below_map j hr k x
  have hn : 0 ≤ H := by norm_num
  have hs : H ≤ 1 := by norm_num
  have cont : mer j r k 1 = mer j r (k + 1) 0 := by simp [mer]
  rw [← mul_assoc, (m _).div_eq n isPreconnected_Icc
        (left_mem_Icc.mpr hn) (right_mem_Icc.mpr hn),
      ratio_step (turn j L hr k),
      (m _).div_eq s isPreconnected_Icc
        (left_mem_Icc.mpr hs) (right_mem_Icc.mpr hs),
      ratio_step (repeat_turn j L hr k), cont]

private theorem cuffSection_after_turns :
    L.cornerSection N (above j r (8 * j + 3) 0) =
      L.first N.edge ^ (11 * j + 4) * L.cornerSection N (above j r 0 0) := by
  have h := L.cornerSection_period N (p r 0) (α j 0 0) (q r 0) (β 0) (11 * j + 4 : ℕ) 0
  have hp : (8 * j + 3 : ℝ) ≠ 0 := by positivity
  rw [show α j 0 0 + ((11 * j + 4 : ℕ) : ℤ) = α j (8 * j + 3) 0 by simp [α, hp]] at h
  rw [← zpow_natCast]
  simpa [above] using h

private theorem meridian_after_turns : mer j r (8 * j + 3) 0 = mer j r 0 0 := by
  have h : ((1 : ℝ) : 𝕋) = 0 := AddCircle.coe_period _
  have hp : (8 * j + 3 : ℝ) ≠ 0 := by positivity
  simp [mer, z, hp, h]

/-- Corner word `(yZ)^p c^s`, under analogous extension assumptions. -/
public theorem corner_relation {w : ℝ} (hw : 0 < w)
    (good : ∀ x : AmbientCapPoint, 0 < ‖x.1‖ → ‖x.1‖ < w → capped 1 exceptionalChart.raw x ∈ ext)
    (h : Flat (pull A (capped 1 exceptionalChart.raw ∘ cornerTwist j)) {x | ‖x.1‖ < w}) :
    (L.seam ⟨false, 2⟩ * L.seam ⟨true, 2⟩) ^ (8 * j + 3) *
      L.first ⟨false, 2⟩ ^ (11 * j + 4) = 1 := by
  obtain ⟨r, hr0, hr'⟩ := exists_between
    (lt_min hw (lt_min exceptionalChart.pos (by norm_num [Seam.rotLo] : 0 < Seam.rotLo)))
  obtain ⟨hrw, hr1⟩ := lt_min_iff.mp hr'
  have hr : Small r := ⟨hr0, (lt_min_iff.mp hr1).1, (lt_min_iff.mp hr1).2.le⟩
  have hf : Flat (pull A (disk j)) (Metric.closedBall 0 r) :=
    h.pull (f := fun z => (z, 0, 0)) (by fun_prop)
      (fun z hz => lt_of_le_of_lt (mem_closedBall_zero_iff.mp hz) hrw)
  obtain ⟨K, hK⟩ := hf.convex (convex_closedBall ..)
  have mem (k : ℕ) (x : ℝ) : disk j (mer j r k x) ∈ ext := by
    have hz : ‖(cornerTwist j (mer j r k x, 0, 0)).1‖ = r := norm_z hr.pos _
    exact good _ (hz.symm ▸ hr.pos) (hz.symm ▸ hrw)
  let t := L.seam N.edge * L.seam S.edge
  let P (k : ℕ) := K (mer j r k 0) / L.cornerSection N (above j r k 0)
  have go (k : ℕ) : P 0 * t ^ k = P k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← mul_assoc, ih]
      exact step j L hr mem K hK k
  change t ^ (8 * j + 3) * L.first N.edge ^ (11 * j + 4) = 1
  apply mul_left_cancel (a := P 0)
  rw [← mul_assoc, go, mul_one]
  unfold P
  rw [meridian_after_turns, ratio_step (cuffSection_after_turns j L)]

end Yamabe.Surgery.Holonomy.Quarter

end

end OAI
