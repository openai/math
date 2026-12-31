module

public import OAI.NumberTheory.Langlands.LMS.Stage.Anchor
public import OAI.NumberTheory.Langlands.LMS.Stage.StageCost
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.SunJ
import OAI.NumberTheory.Langlands.CAT0Line
import OAI.NumberTheory.Langlands.SlideLimit
import OAI.NumberTheory.Langlands.LMS.Solar.SolarOrder

/-!
# Anchor-line parallel set

The two J-pairings of a point with anchors of opposite sign are
the negatives of Busemann functions along the orbit of anchors
(the specialized anchor line at that site). Thus `Anchor.Parallel` is
the metric parallel predicate; glide along this line there is characterized
by longitude and distance bound.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LMS.Stage

open EN Lab

variable {V : Type} {n : V → ℝ}
  {C : Ac.{0}} [Tensor C] [Rows C] {S : Stage C n} {K : LabelKit}
  {A B : Lab K}

namespace Anchor

variable (a : S.Anchor K) (p : RefSite V)

def orbit (A : Lab K) (t : ℝ) : S.sys p (a.reg.row A) := S.sun p (a.D A t)

theorem orbit_zero (A) : a.orbit p A 0 = 0 := by
  rw [orbit, a.zero, (S.sun p).map_zero]

theorem orbit_line (A) : IsGeoLine (a.orbit p A) :=
  .of_dist _ (a.line p A)

theorem orbit_speed (A) :
    dist (a.orbit p A 1) (a.orbit p A 0) ^ 2 = a.rate A := by
  rw [a.orbit_zero, orbit, (S.sun p).dist_zero, rate]

theorem dist_D_zero (A) (t) : dist (a.D A t) 0 = |t| * dist (a.D A 1) 0 := by
  simpa only [sun_gen, a.zero, sub_zero] using a.line .gen A t 0

theorem dilate_D (A) (t) {r : ℝ} (hr : 0 ≤ r) :
    dilate r (a.D A t) = a.D A (r*t) := by
  refine (IsRadialPoint.eq ⟨?_, ?_⟩ hr).symm
  · rw [a.dist_D_zero, abs_mul, abs_of_nonneg hr, mul_assoc, ← a.dist_D_zero]

  · have h := a.line .gen A (r*t) t
    rw [sun_gen, sun_gen, ← sub_one_mul, abs_mul, mul_assoc, ← a.dist_D_zero] at h
    exact h

open _root_.Filter

theorem J_forward (x : S.sys p (a.reg.row A)) :
    S.J p (a.D A 1) x =
      -(titsEnd (a.orbit p A)).busemann (a.orbit p A 0) x := by
  rw [a.orbit_zero]
  refine tendsto_nhds_unique (((S.sunFamily _ p).tendsto_J _ _).congr' ?_)
    (Tits.tendsto_neg_busemann ..)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he := (a.orbit_line p A).end_ray 0 ht
  rw [a.orbit_zero, zero_add] at he
  rw [a.dilate_D _ _ ht, mul_one, he]; rfl

theorem J_backward (x : S.sys p (a.reg.row A)) :
    S.J p (a.D A (-1)) x =
      -(titsBack (a.orbit p A)).busemann (a.orbit p A 0) x := by
  rw [a.orbit_zero]
  refine tendsto_nhds_unique (((S.sunFamily _ p).tendsto_J _ _).congr' ?_)
    (Tits.tendsto_neg_busemann ..)
  filter_upwards [eventually_ge_atTop 0] with t ht
  have he := (a.orbit_line p A).back_ray 0 ht
  rw [a.orbit_zero, zero_sub] at he
  rw [a.dilate_D _ _ ht, mul_neg_one, he]; rfl

theorem parallel_iff (x : S.sys p (a.reg.row A)) :
    a.Parallel p x ↔ GeoParallel (a.orbit p A) x := by
  rw [Parallel, a.J_forward, a.J_backward, ← neg_add, neg_eq_zero]
  rfl

theorem closed_parallel (A) : IsClosed {x : S.sys p (a.reg.row A) | a.Parallel p x} := by
  simp_rw [a.parallel_iff]
  exact isClosed_geoParallel _

theorem convex_parallel (A) : GeoConvex {x : S.sys p (a.reg.row A) | a.Parallel p x} := by
  simp_rw [a.parallel_iff]
  exact (a.orbit_line p A).convex_parallel

theorem J_pair_nonpos (x : S.sys p (a.reg.row A)) :
    S.J p (a.D A 1) x + S.J p (a.D A (-1)) x ≤ 0 := by
  rw [a.J_forward, a.J_backward, ← neg_add, neg_nonpos]
  exact (a.orbit_line p A).sum_nonneg x

theorem parallel_orbit (A) (t) : a.Parallel p (a.orbit p A t) :=
  (a.parallel_iff ..).mpr ((a.orbit_line p A).parallel t)

theorem parallel_zero (A) : a.Parallel p (0 : S.sys p (a.reg.row A)) :=
  a.orbit_zero p A ▸ a.parallel_orbit p A 0

theorem lon_zero (A) : a.lon p (0 : S.sys p (a.reg.row A)) = 0 :=
  SunMap.J_zero_right ..

def glide (x : S.sys p (a.reg.row A)) : ℝ → S.sys p (a.reg.row A) :=
  slide (a.orbit p A) x

theorem glide_orbit (A) (s t) :
    a.glide p (a.orbit p A s) t = a.orbit p A (s+t) :=
  (a.orbit_line p A).slide_line s t

theorem glide_origin (A) (t) :
    a.glide p 0 t = a.orbit p A t := by
  simpa only [a.orbit_zero, zero_add] using a.glide_orbit p A 0 t

theorem glide_mem {s : Set (S.sys p (a.reg.row A))}
    (hc : IsClosed s) (hg : GeoConvex s) (ho : ∀ t, a.orbit p A t ∈ s)
    {x} (hx : x ∈ s) (t) : a.glide p x t ∈ s := by
  apply hc.mem_of_tendsto ((a.orbit_line p A).tendsto_interp_slide x t)
  filter_upwards [eventually_ge_atTop 1] with u hu
  exact hg hx (ho _) (by positivity) (inv_le_one_of_one_le₀ hu)

theorem glide_cancel (t) {x : S.sys p (a.reg.row A)} (hx : a.Parallel p x) :
    a.glide p (a.glide p x t) (-t) = x :=
  (a.orbit_line p A).slide_cancel ((a.parallel_iff ..).mp hx) t

theorem dist_glide_sq (x : S.sys p (a.reg.row A)) (t) :
    dist (a.glide p x t) x ^ 2 = t ^ 2 * a.rate A := by
  rw [glide, (a.orbit_line p A).dist_slide_base, mul_pow, sq_abs, a.orbit_speed]

variable {a p}

namespace Parallel

theorem dilate {x : S.G (a.reg.row A)} (hx : a.Parallel .gen x) (r : ℝ) :
    a.Parallel .gen (dilate r x) := by
  rw [Parallel, S.J_gen, S.J_gen] at hx ⊢
  rw [← dilate_clamp, pairing_dilate_right _ _ (le_max_right _ _),
    pairing_dilate_right _ _ (le_max_right _ _), ← mul_add, hx, mul_zero]

variable {x y : S.sys p (a.reg.row A)} (hx : a.Parallel p x)
include hx

theorem geo : GeoParallel (a.orbit p A) x :=
  (a.parallel_iff ..).mp hx

theorem glide (t) : a.Parallel p (a.glide p x t) :=
  (a.parallel_iff ..).mpr ((a.orbit_line p A).parallel_slide hx.geo t)

theorem glide_glide (s t) : a.glide p (a.glide p x s) t = a.glide p x (s+t) :=
  (a.orbit_line p A).slide_slide hx.geo s t

theorem lon_glide (t) : a.lon p (a.glide p x t) = a.lon p x + t * a.rate A := by
  rw [lon, lon, a.J_forward, a.J_forward, Anchor.glide, ← Tits.busemann_add _ _ x,
    (a.orbit_line p A).busemann_slide hx.geo, a.orbit_speed]
  ring

theorem dist_sq (hy : a.Parallel p y) (t) :
    dist (a.glide p x t) y ^ 2 =
      dist x y ^ 2 + 2*t*(a.lon p x - a.lon p y) + t ^ 2 * a.rate A := by
  rw [Anchor.glide, (a.orbit_line p A).dist_slide_sq hx.geo hy.geo,
    a.orbit_speed, lon, lon, a.J_forward, a.J_forward, neg_sub_neg, Tits.busemann_sub]

theorem eq_glide (hy : a.Parallel p y) {t : ℝ}
    (he : a.lon p y = a.lon p x + t * a.rate A)
    (hd : dist y x ^ 2 ≤ t ^ 2 * a.rate A) : y = a.glide p x t := by
  apply Eq.symm
  rw [← dist_eq_zero, ← sq_eq_zero_iff]
  refine le_antisymm ?_ (sq_nonneg _)
  rw [hx.dist_sq hy, he, dist_comm]
  linarith

end Parallel
end Anchor
end OAI.NumberTheory.Langlands.LMS.Stage
