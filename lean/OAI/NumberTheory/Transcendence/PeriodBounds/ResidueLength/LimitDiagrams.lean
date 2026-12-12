module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy
public import OAI.NumberTheory.Transcendence.Schanuel.CAT.Disk

/-!
# Limit diagrams with representatives

Interface for *Arithmetic estimates* realization (H4c, K3.4). Forward maps chosen on
points (casts), over a filter of approximations. Distances match in
the limit *after division* by u. `TracksLimit` allows error vanishing on
the same scale.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel CAT Filter SurfaceEnergy SurfaceMetric
open scoped Topology unitInterval

variable {J X : Type*} {Y : J → Type*} [MetricSpace X] [∀ j, MetricSpace (Y j)]

def TracksLimit (l : Filter J) (u : J → ℝ) (act : ∀ j, C(X, Y j))
    (x : X) (a : ∀ j, Y j) : Prop :=
  Tendsto (fun j => dist (a j) (act j x) / u j) l (𝓝 0)

variable {l : Filter J} {u : J → ℝ} {act : ∀ j, C(X, Y j)}

lemma presage_act (x : X) : TracksLimit l u act x (fun j => act j x) := by
  simp [TracksLimit, tendsto_const_nhds]

/-- Finite tolerance form. -/
lemma TracksLimit.eventually {x : X} {a : ∀ j, Y j} (h : TracksLimit l u act x a)
    (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ j in l, dist (a j) (act j x) / u j < ε :=
  Tendsto.eventually h (gt_mem_nhds he)

lemma TracksLimit.trans {x : X} {a b : ∀ j, Y j} (h : TracksLimit l u act x a)
    (hu : ∀ j, 0 < u j)
    (d : Tendsto (fun j => dist (b j) (a j) / u j) l (𝓝 0)) :
    TracksLimit l u act x b := by
  have k := d.add h
  rw [add_zero] at k
  refine squeeze_zero (fun j => div_nonneg dist_nonneg (hu j).le) (fun j => ?_) k
  rw [← add_div]
  exact div_le_div_of_nonneg_right (dist_triangle ..) (hu j).le

variable [Space X] [WSpace X] [∀ j, Space (Y j)] [∀ j, WSpace (Y j)]

structure Picture (l : Filter J) (u : J → ℝ) (act : ∀ j, C(X, Y j)) : Prop where
  pos (j : J) : 0 < u j
  near (x : X) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in l, ∀ y, dist (act j y) (act j x) / u j ≤ 3 * dist y x + ε
  dist_lim {x y : X} {a b : ∀ j, Y j}
      (ha : TracksLimit l u act x a) (hb : TracksLimit l u act y b) :
    Tendsto (fun j => dist (a j) (b j) / u j) l (𝓝 (dist x y))
  chord_lim {x y : X} {a b : ∀ j, Y j}
      (ha : TracksLimit l u act x a) (hb : TracksLimit l u act y b) (t : I) :
    TracksLimit l u act (chord x y t) (fun j => chord (a j) (b j) t)
  fee_lim
      {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S] [CompactSpace S]
      {ι : Type} [Finite ι] {P : ι → Port S} (h : Legal P)
      {x : ι → X} {a : ∀ j, ι → Y j}
      (ha : ∀ i, TracksLimit l u act (x i) (fun j => a j i)) :
    Tendsto (fun j => fee P (a j) / u j ^ 2) l (𝓝 (fee P x))
  disk (v : C(Circle, X)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in l, ∀ z ∈ Metric.closedBall (0 : ℂ) 1,
      dist (CAT.fill ((act j).comp v) z) (act j (CAT.fill v z)) / u j < ε
  compact {s : Set X} (ks : IsCompact s) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ j in l, ∀ x ∈ s, ∀ y ∈ s, |dist (act j x) (act j y) / u j - dist x y| < ε

lemma Picture.dist_act (h : Picture l u act) (x y : X) :
    Tendsto (fun j => dist (act j x) (act j y) / u j) l (𝓝 (dist x y)) :=
  h.dist_lim (presage_act x) (presage_act y)

end OAI.NumberTheory.Transcendence.PeriodBounds
