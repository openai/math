module

public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good
public import OAI.NumberTheory.Langlands.LatticeModifications.Compression.Wave
public import OAI.NumberTheory.Langlands.EN.Splice
public import OAI.NumberTheory.Langlands.RayDefs
import OAI.NumberTheory.Langlands.CAT0Ray
import OAI.NumberTheory.Langlands.EN.Splice.SpliceBasic
import OAI.NumberTheory.Langlands.EN.Solar
import OAI.NumberTheory.Langlands.CAT0RadialCalculus
import OAI.NumberTheory.Langlands.MeanProduct

/-!
# Mapping thermal states

Thermal states are clear and map across specializations isometric on the
clear set; and they respect splicing. This follows from the intrinsic
construction by limits of barycenters.
-/

public section

open OAI.NumberTheory.Langlands EN LatticeModifications.Compression Controller
open _root_.Filter

variable {G H J : Geo finiteKit} {ι : Type} [Fintype ι] {M : Lab finiteKit}

namespace OAI.NumberTheory.Langlands.EN.Splice

variable (p : Splice G H J) (A : ALab finiteKit) (T : ℝ)

lemma join_center (x : State G A.lab) (y) (C : Lab finiteKit) :
    p.join (center A T x C) (center A T y C) = center A T (p.join x y) C := by
  apply IsGeoMean.eq
  have e : orbit A T (p.join x y) C =
      fun i => p.join (orbit A T x C i) (orbit A T y C i) := by
    funext i
    rw [orbit, orbit, orbit, join_push, join_tens, join_anchor]
  rw [e]
  exact ((orbit_mean A T x C).prod (orbit_mean A T y C)).map (p.bundled_isometry _)

variable [Split G] [Split H] [Split J]

lemma join_average (x : State G A.lab) (y) :
    p.join (average A T x) (average A T y) = average A T (p.join x y) := by
  refine tendsto_nhds_unique_of_eventuallyEq
    (p.tendsto_join (tendsto_split ..) (tendsto_split ..)) (tendsto_split ..)
    (.of_forall fun C => ?_)
  dsimp only
  rw [← join_center, split_join]

lemma join_cell (c : Cell) :
    p.join (c.thermal G T) (c.thermal H T) = c.thermal J T := by
  unfold Cell.thermal
  rw [join_average, join_push, join_tens, join_anchor, join_zero]

lemma join_thermal (b : Box ι) :
    p.join (b.thermal G T) (b.thermal H T) = b.thermal J T := by
  unfold Box.thermal
  rw [join_tensPi]
  simp only [join_cell]

lemma join_W (b : Box ι) (u : Option (Smooth ι M)) (i) :
    p.join (b.W G u T i) (b.W H u T i) = b.W J u T i := by
  refine ((b.diffused ..).map₂ (b.diffused ..) p.join
    (fun _ _ _ _ _ => p.join_interp ..)).unique (b.diffused ..) (fun j => ?_) i
  rw [Box.Z, Box.Z, Box.Z, join_push, join_tens, join_thermal, join_zero]

lemma join_state (b : Box ι) (u : Option (Smooth ι M)) :
    p.join (b.state G u T) (b.state H u T) = b.state J u T := by
  simpa only [Box.W_zero] using p.join_W T b u 0

end OAI.NumberTheory.Langlands.EN.Splice

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Clear

variable (C : Clear G) (A : ALab finiteKit) (T : ℝ)

lemma zero_mem (M) : 0 ∈ C.set M := by
  simpa only [anchor_zero] using C.line M 0

lemma orbit_mem {x} (h : x ∈ C.set A.lab) (D i) :
    orbit A T x D i ∈ C.set _ :=
  C.gate _ _ (C.prod _ _ (C.line ..) h)

lemma center_mem {x} (h : x ∈ C.set A.lab) (D) :
    center A T x D ∈ C.set _ :=
  (shell ..).mem (C.convex _) (C.closed _) (C.orbit_mem A T h D)

section
variable [Split G]

lemma average_mem {x} (h : x ∈ C.set A.lab) :
    average A T x ∈ C.set _ :=
  (C.closed _).mem_of_tendsto (tendsto_split ..)
    (.of_forall fun D => (C.proj _ (C.center_mem A T h D)).2)

lemma cell_mem (c : Cell) :
    c.thermal G T ∈ C.set _ :=
  C.average_mem _ _ (C.gate _ _ (C.prod _ _ (C.line ..) (C.zero_mem _)))

lemma thermal_mem (b : Box ι) :
    b.thermal G T ∈ C.set _ := by
  rw [Box.thermal_eq]
  exact C.average_mem _ _ (C.gate _ _ (C.prod _ _ (C.line ..) (C.zero_mem _)))

variable (b : Box ι) (u : Option (Smooth ι M))

lemma Z_mem (i) :
    b.Z G u T i ∈ C.set _ :=
  C.gate _ _ (C.prod _ _ (C.thermal_mem ..) (C.zero_mem _))

lemma W_mem (i) :
    b.W G u T i ∈ C.set _ :=
  (b.diffused ..).mem (C.convex _) (C.closed _) (C.Z_mem T b u) i

lemma state_mem :
    b.state G u T ∈ C.set _ := by
  rw [← Box.W_zero]
  exact C.W_mem ..

end

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Clear

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Clear.Preserved

variable {C : Clear G} {f : Solar G H} (hf : C.Preserved f)
include hf

lemma map_interp {x y} (hx : x ∈ C.set M) (hy : y ∈ C.set M) (t : ℝ) :
    f (interp x y t) = interp (f x) (f y) t := by
  rw [← interp_clamp, ← interp_clamp (f x)]
  have h := le_max_left 0 (min t 1)
  have h' := max_le zero_le_one (min_le_right t 1)
  apply eq_interp h h' <;> rw [hf _ _ hx _ hy]
  · exact (f.dist_le ..).trans (dist_interp_left _ _ h h').le
  · exact (f.dist_le ..).trans (dist_interp_right _ _ h h').le

lemma map_diffused {α} {z w : ℤ → State G M}
    (h : Diffused α z w) (hz : ∀ i, z i ∈ C.set M) :
    Diffused α (fun i => f (z i)) (fun i => f (w i)) where
  pos := h.pos
  le := h.le
  eq i := by
    have hw := h.mem (C.convex _) (C.closed _) hz
    have hn : neighbors w i ∈ C.set M := (C.convex M).interp_mem (hw _) (hw _) _
    rw [h.eq, hf.map_interp hn (hz i), neighbors, neighbors, hf.map_interp (hw _) (hw _)]
  fin := by simpa [← Set.range_comp] using! h.fin.image (fun x => f x)

variable (A : ALab finiteKit) (T : ℝ)

lemma map_center {x} (hx : x ∈ C.set A.lab) (D) :
    f (center A T x D) = center A T (f x) D := by
  apply IsGeoMean.eq
  have e : orbit A T (f x) D = fun i => f (orbit A T x D i) := by
    funext i
    rw [orbit, orbit, f.map_push, f.map_tens, f.map_anchor]
  rw [e]
  exact (orbit_mean ..).mapOn (C.convex _) (C.closed _).isComplete
    (fun _ _ _ => C.orbit_mem A T hx _ _) (hf _)

variable [Split G] [Split H]

lemma map_average {x} (hx : x ∈ C.set A.lab) :
    f (average A T x) = average A T (f x) := by
  symm
  refine (tracks_center ..).unique ?_
  refine squeeze_zero (fun _ => dist_nonneg) (fun D => ?_) (tendsto_center A T x)
  rw [← hf.map_center A T hx, ← f.map_anchor, ← f.map_tens]
  exact f.dist_le ..

lemma map_cell (c : Cell) :
    f (c.thermal G T) = c.thermal H T := by
  unfold Cell.thermal
  rw [hf.map_average, f.map_push, f.map_tens, f.map_anchor, f.map_zero]
  exact C.gate _ _ (C.prod _ _ (C.line ..) (C.zero_mem _))

lemma map_thermal (b : Box ι) :
    f (b.thermal G T) = b.thermal H T := by
  rw [Box.thermal_eq, Box.thermal_eq]
  unfold Box.pre
  rw [hf.map_average, f.map_push, f.map_tens, f.map_anchor, f.map_zero]
  exact C.gate _ _ (C.prod _ _ (C.line ..) (C.zero_mem _))

variable (b : Box ι) (u : Option (Smooth ι M))

lemma map_W (i) :
    f (b.W G u T i) = b.W H u T i := by
  refine (hf.map_diffused (b.diffused ..) (C.Z_mem T b u)).unique
    (b.diffused ..) (fun j => ?_) i
  rw [Box.Z, Box.Z, f.map_push, f.map_tens, hf.map_thermal, f.map_zero]

lemma map_state :
    f (b.state G u T) = b.state H u T := by
  simpa only [Box.W_zero] using hf.map_W T b u 0

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Clear.Preserved

namespace OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good

variable {w : ℝ} (g : Good H w) (b : Box ι) (u : Option (Smooth ι M))
include g

/-- Thermal state ray in the physical geometry. -/
lemma state_ray :
    IsGeoRay (b.state H u) ∧ b.state H u 0 = 0 := by
  obtain ⟨K, k, cone, C, f, h⟩ := g.source
  have := k.split
  have := g.split
  have rad (s) (hs : 0 ≤ s) : b.state K u s = dilate s (b.state K u 1) := by
    simpa using b.state_mul K u 1 hs
  constructor
  · refine IsGeoRay.of_dist (dist (b.state K u 1) 0) ?_
    intro s t hs ht
    rw [← h.map_state, ← h.map_state,
      h _ _ (C.state_mem ..) _ (C.state_mem ..), rad s hs, rad t ht]
    exact dist_dilate_dilate _ hs ht
  · rw [← h.map_state, rad 0 le_rfl, zero_dilate, f.map_zero]

lemma state_dist {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (b.state H u s) (b.state H u t) = |s - t| * dist (b.state H u 1) 0 := by
  obtain ⟨r, h⟩ := g.state_ray b u
  rw [r hs ht, h]

lemma state_radial {S t : ℝ} (hs : 0 ≤ S) (ht : 0 ≤ t) (le : t ≤ 1) :
    b.state H u (t * S) = interp 0 (b.state H u S) t := by
  obtain ⟨r, h⟩ := g.state_ray b u
  rw [← h, r.interp le_rfl hs ht le, mul_zero, zero_add]

lemma state_lon {T : ℝ} (ht : 0 ≤ T) :
    lon (b.state H u T) = T * lon (b.state H u 1) := by
  obtain ⟨K, k, cone, C, f, h⟩ := g.source
  have := k.split
  have := g.split
  rw [← h.map_state, ← h.map_state, f.lon_map, f.lon_map, ← lon_dilate _ ht,
    ← b.state_mul _ _ _ ht, mul_one]

lemma dist_W (i j) {T : ℝ} (ht : 0 ≤ T) :
    dist (b.W H u T i) (b.W H u T j) = T * dist (b.W H u 1 i) (b.W H u 1 j) := by
  obtain ⟨K, k, cone, C, f, h⟩ := g.source
  have := k.split
  have := g.split
  have d (t) := h _ _ (C.W_mem t b u i) _ (C.W_mem t b u j)
  simp only [h.map_W] at d
  rw [d, d, ← dist_dilate _ _ ht, ← Box.W_mul _ _ _ _ ht, ← Box.W_mul _ _ _ _ ht, mul_one]

end OAI.NumberTheory.Langlands.LatticeModifications.Compression.Good
