module

public import OAI.NumberTheory.Langlands.GradeAccess.Tuned
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Many
public import OAI.NumberTheory.Langlands.GradeAccess.Raw
public import OAI.NumberTheory.Langlands.GradeAccess.Valid.Graded
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.Angle
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bins.Approx
import OAI.NumberTheory.Langlands.RankedMoments

/-!
# Reading velocity pairs by bin grading
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GradeAccess

open _root_.Filter MeasureTheory GaloisReciprocity Gr
open scoped _root_.Topology

variable {I : Type} {L : I → Type} [∀ i, CompleteLattice (L i)] [∀ i, Ranked (L i)]
  [∀ i, CutOK (L i)] {U : UFrame I}
  {Y D E : ∀ i, Score2 (L i)}
  {M : Type} [CompleteLattice M] [Ranked M]

/-- Select one test for exact derivative recovery. -/
theorem _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Gr.many_tracks [VelocityKit] (hm : MassOne U L)
    (hy : ∀ᶠ i in U.f, (Y i).Bounded)
    (hd : Bins.Approx U D) (he : Bins.Approx U E) :
    ∀ᶠ b in Bins.many U, Tracks U Y D E b :=
  Bins.many_tendsto <| Bins.tendsto_grade_dist Y D E hm hy hd <|
    (angular Y (hd.tame hm) (he.tame hm)).distance.eventually

namespace Tuned

variable [VelocityKit] {g : GradeAccess L M} {b : I → Bins}
  (h : g.Tuned U Y b)
include h

theorem speed_sq (hd : Bins.Approx U D) : speed U D ^ 2 = (g.vel D).pair (g.vel D) := by
  refine tendsto_nhds_unique ((hd.tame h.mass).tendsto.pow 2) ((h.tendsto_self_vel hd).congr ?_)
  intro i
  rw [Score2.dist_eq, Score2.toScore_zero, Score.d2_zero_sq]

variable (hd : Bins.Approx U D) (he : Bins.Approx U E)
include hd he

theorem grDist :
    Tendsto (fun i => (b i).grDist (Y i) (D i) (E i)) U.f
      (𝓝 (dist (g.vel D) (g.vel E))) :=
  h.tendsto_dist_vel hd he

/-- Universal velocity upper bound via near-base ray distances. -/
theorem le_rayDist {Z : ∀ i, Score2 (L i)}
    (hy : Tendsto (fun i => dist (Y i) (Z i)) U.f (𝓝 0)) {t r : ℝ} (ht : 0 < t)
    (hr : Tendsto (fun i => Bins.rayDist (Z i) (D i) (E i) t) U.f (𝓝 r)) :
    dist (g.vel D) (g.vel E) ≤ r := by
  have hc := (hr.add ((hy.const_mul 2).div_const t)).add ((h.mesh.const_mul 2).div_const t)
  rw [mul_zero, zero_div, add_zero, add_zero] at hc
  refine le_of_tendsto_of_tendsto (h.grDist hd he) hc ?_
  filter_upwards [h.mass, h.fit] with i hm hf
  exact (VelocityKit.upper hm hf ht _ _).trans (add_le_add (rayDist_le _ _ _ _ ht) le_rfl)

/-- Selection-independent! Sharing one nonzero ray-time gives equality
of velocities. The grading base only needs to be nearby. -/
theorem twin {Z : ∀ i, Score2 (L i)} (hy : Tendsto (fun i => dist (Y i) (Z i)) U.f (𝓝 0))
    {t : ℝ} (ht : 0 < t) (ha : Tendsto
      (fun i => dist (Z i + (D i).scale t) (Z i + (E i).scale t)) U.f (𝓝 0)) :
    g.vel D = g.vel E :=
  dist_le_zero.mp (h.le_rayDist hd he hy ht (by simpa [Bins.rayDist] using ha.div_const t))

theorem le_dDist :
    dist (g.vel D) (g.vel E) ≤ dDist U Y D E := by
  have ang := (angular Y (hd.tame h.mass) (he.tame h.mass)).distance
  refine ge_of_tendsto ang.outer ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact h.le_rayDist hd he (by simp) ht (ang.inner t)

private theorem gap :
    2 * ((g.vel D).pair (g.vel E) - dPair U Y D E) =
      dDist U Y D E ^ 2 - dist (g.vel D) (g.vel E) ^ 2 := by
  rw [(angular Y (hd.tame h.mass) (he.tame h.mass)).dist_sq, h.speed_sq hd, h.speed_sq he,
    Score2.dist_eq, Score.d2_sq (g.vel D).l2 (g.vel E).l2]
  ring

/-- Universal lower bound. -/
theorem dPair_le :
    dPair U Y D E ≤ (g.vel D).pair (g.vel E) := by
  linarith only [h.gap hd he, pow_le_pow_left₀ dist_nonneg (h.le_dDist hd he) 2]

/-- Exact computation for selected tests. -/
theorem dPair_eq (ht : Tracks U Y D E b) :
    dPair U Y D E = (g.vel D).pair (g.vel E) := by
  have hc := h.gap hd he
  rw [tendsto_nhds_unique (h.grDist hd he) ht] at hc
  linarith only [hc]

end Tuned

end OAI.NumberTheory.Langlands.GradeAccess
