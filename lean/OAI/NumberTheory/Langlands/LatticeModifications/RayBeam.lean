module

public import Mathlib.Analysis.Real.Sqrt
public import OAI.NumberTheory.Langlands.Rate
public import OAI.NumberTheory.Langlands.EN.TensPi

import OAI.NumberTheory.Langlands.LatticeModifications.WaveShadow
import OAI.NumberTheory.Langlands.EntropyGeoMetric

/-!
# Beams

Total construction producing geodesic rays from the row trajectories,
commuting exactly with rate refinement.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.Filter Real EN

/-- Geodesic from zero, with quadratic speed. -/
structure RayBeam (X : Type*) [MetricSpace X] [Zero X] where
  point : ℝ → X
  variance : ℝ
  start : point 0 = 0
  ray {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (point s) (point t) ^ 2 = (s-t)^2 * variance

namespace RayBeam

variable {X : Type*} [MetricSpace X] [Zero X] (x : RayBeam X)

lemma variance_eq : x.variance = dist (x.point 1) 0 ^ 2 := by
  simpa [start] using (x.ray zero_le_one le_rfl).symm

lemma variance_nonneg : 0 ≤ x.variance := variance_eq x ▸ sq_nonneg _

lemma dist_eq {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) :
    dist (x.point s) (x.point t) = |s-t| * √x.variance := by
  rw [← sq_eq_sq₀ dist_nonneg (by positivity), x.ray hs ht, mul_pow, sq_abs,
    sq_sqrt x.variance_nonneg]

instance : Zero (RayBeam X) := ⟨⟨fun _ => 0,0,rfl,fun _ _ => by simp⟩⟩

/-- Reparameterize. -/
def scale (u : ℝ) : RayBeam X where
  point t := x.point (|u| * t)
  variance := u^2*x.variance
  start := by simp [start]
  ray hs ht := by
    rw [x.ray (by positivity) (by positivity), ← mul_sub, mul_pow, sq_abs]
    ring

variable {K : LabelKit} {R : RateAtlas K} {G : Geo K} {A B : Lab K} {L : Lab finiteKit}

/-- Taking the component at one physical rate. -/
def take (x : RayBeam (R.Family G L)) (w : PosReal) : RayBeam (State G (R w L)) where
  point t := repeated (x.point t w)
  variance := w * x.variance
  start := by rw [start]; rfl
  ray hs ht := by
    change dist (x.point _ w) (x.point _ w) ^ 2 = _
    rw [RateAtlas.Family.dist_sq_apply,x.ray hs ht,mul_left_comm]

/-- Product beam. -/
def tens (x : RayBeam (State G A)) (y : RayBeam (State G B)) :
    RayBeam (State G (A.prod B)) where
  point t := x.point t ⊗ₑ y.point t
  variance := x.variance + y.variance
  start := by simp [start]
  ray hs ht := by rw [dist_tens_sq,x.ray hs ht,y.ray hs ht,mul_add]

def pi {ι : Type*} [Fintype ι] {D : ι → Lab K}
    (p : Lab.Parts A D) (b : ∀ i, RayBeam (State G (D i))) : RayBeam (State G A) where
  point t := tensPi p fun i => (b i).point t
  variance := ∑ i, (b i).variance
  start := by simp [start,tensPi_zero]
  ray hs ht := by
    rw [dist_tensPi, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => (b i).ray hs ht

def anchors (R : RateAtlas K) (G : Geo K) (L : Lab finiteKit) :
    RayBeam (R.Family G L) where
  point t :=
    { atRate := fun w => anchor (G.pull (R w)) L t
      coherence := fun h => by unfold anchor; rw [R.joinState_warm, R.joinState_zero] }
  variance := rate (G.pull (R 1)) L
  start := by exact RateAtlas.Family.ext (funext fun _ => anchor_zero ..)
  ray _ _ := by
    change dist (anchor (G.pull (R 1)) L _) (anchor (G.pull (R 1)) L _) ^ 2 = _
    rw [dist_anchor,mul_pow,sq_abs,sq_sqrt (rate_nonneg ..)]

def Tracks (x : RayBeam X) (f : ℝ → X) (v ε : ℝ) : Prop :=
  x.variance = v^2 ∧ ∀ t, 0 < t → dist (x.point t) (f t) ≤ 5*ε*t

open Classical in
def straighten (f : ℝ → X) (v ε : ℝ) : RayBeam X :=
  if h : ∃ x : RayBeam X, x.Tracks f v ε then h.choose else 0

lemma tracks_straighten [CAT0 X] [CompleteSpace X] {f : ℝ → X} {v ε : ℝ}
    (hε : 0 ≤ ε)
    (hf : ∀ s : ℝ, 0 < s → ∀ᶠ t : ℝ in atTop, dist (f s) (interp 0 (f t) (s/t)) ≤ s*ε)
    (hv : |dist 0 (f 1) - v| ≤ ε) (hv' : 3*ε < v) :
    (straighten f v ε).Tracks f v ε := by
  obtain ⟨g,h0,hr,ht⟩ := shadow_speed hε hf hv hv'
  unfold straighten
  split
  · rename_i h; exact h.choose_spec
  · rename_i h
    exfalso
    apply h
    refine ⟨⟨g,v^2,h0,fun hs ht => ?_⟩, rfl,ht⟩
    rw [hr _ _ hs ht,mul_pow,sq_abs]

lemma tracks_straighten_family {f : ℝ → R.Family G L} {v ε : ℝ}
    (hε : 0 ≤ ε)
    (hf : ∀ s : ℝ, 0 < s → ∀ᶠ t : ℝ in atTop,
      dist (f s 1) (interp 0 (f t 1) (s/t)) ≤ s*ε)
    (hv : |dist 0 (f 1 1) - v| ≤ ε) (hv' : 3*ε < v) :
    (straighten f v ε).Tracks f v ε := by
  apply tracks_straighten hε _ hv hv'
  intro s hs
  filter_upwards [hf s hs] with t ht
  change dist (f s 1) ((interp 0 (f t) (s/t)) 1) ≤ _
  rw [RateAtlas.Family.interp_one]
  exact ht

lemma Tracks.atRate {f : ℝ → R.Family G L} {v ε : ℝ} {x : RayBeam (R.Family G L)}
    (h : x.Tracks f v ε) (w : PosReal) :
    (x.take w).Tracks (fun t => repeated (f t w)) (√w * v) (√w * ε) := by
  constructor
  · rw [mul_pow, sq_sqrt w.2.le, ← h.1]; rfl
  · intro s hs
    apply le_trans (b := √w * dist (x.point s) (f s))
    · rw [← sq_le_sq₀ dist_nonneg (by positivity), mul_pow, sq_sqrt w.2.le]
      exact le_of_eq (RateAtlas.Family.dist_sq_apply ..)
    · exact (mul_le_mul_of_nonneg_left (h.2 s hs) (sqrt_nonneg _)).trans_eq (by ring)

end RayBeam

end OAI.NumberTheory.Langlands.LatticeModifications
