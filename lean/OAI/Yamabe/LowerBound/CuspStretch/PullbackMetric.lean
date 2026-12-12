module

public import OAI.Yamabe.LowerBound.CuspStretch.StretchMap
public import OAI.Yamabe.LowerBound.CuspCurvature
import OAI.Yamabe.Surgery.Pants.Collar
import OAI.Yamabe.Manifolds.AtlasLocalDifferential
import OAI.Yamabe.Manifolds.ProductDifferential
import OAI.Yamabe.Manifolds.Bundle.Bundle
import OAI.Yamabe.Manifolds.Riemannian.Regularity
import OAI.Yamabe.Manifolds.Riemannian.ScalarCurvature
import OAI.Yamabe.Manifolds.Density.MetricMeasure

/-!
Pull back the ideal metric along the stretch map and estimate area and scalar curvature.
-/

namespace OAI

noncomputable section

open Filter Topology Set
open scoped Yamabe.NormedInstances

namespace Yamabe.LowerBound.CuspStretch

open Manifolds Surgery Pants Klein

/-- Parameters: ideal metric in the interior, cuff model range through
`0 < p < ρ`, stretch cutoff `δ`. -/
public structure StretchData where
  m : Riemannian Pants
  ideal : IdealMetric m
  ρ : ℝ
  ρ_lt : ρ < width
  cuff (i : Fin 3) (z : ℝ × ℝ) :
    0 < z.1 → z.1 < ρ → m.pull (cuffL i) z = cuspMetric z
  δ : ℝ
  pos : 0 < δ
  small : 3 * δ < ρ

namespace StretchData
variable (s : StretchData)

lemma three_mul_lt_width : 3 * s.δ < width := s.small.trans s.ρ_lt

/-- Pullback metric on the whole extended pants. -/
public def pulledMetric (N : ℕ) : Riemannian Pants := s.m.pull (stretch s.δ N)

variable (N : ℕ)

lemma localDiffeomorphismAt_stretch (x : Pants) : LocalDiffeomorphismAt ⊤ (stretch s.δ N) x :=
    CuspStretch.localDiffeomorphismAt_stretch s.pos s.three_mul_lt_width N x

lemma inside (x : Pants) : 0 < boundary (stretch s.δ N x) := by
  rw [bdry_stretch s.pos s.three_mul_lt_width]
  exact stretchedRadius_pos s.pos N

public lemma regular_pulledMetric : (s.pulledMetric N).SmoothMetric ⊤ := by
  intro x
  exact (s.ideal.geometry (s.inside N x)).1.pullRiem (s.localDiffeomorphismAt_stretch N x).smoothAt
    ((s.localDiffeomorphismAt_stretch N x).of_le le_top).diff_bijective.injective

public lemma scalar_pulledMetric (x : Pants) : (s.pulledMetric N).scalar x = -2 := by
  obtain ⟨h, hs⟩ := s.ideal.geometry (s.inside N x)
  exact (Riemannian.scalar_pull ((s.localDiffeomorphismAt_stretch N x).smoothAt.of_le le_top)
    ⟨((s.localDiffeomorphismAt_stretch N x).of_le le_top).diffEquiv, rfl⟩ (h.of_le le_top)).trans hs

public lemma volume_pulledMetric_le : (s.pulledMetric N).volumeMeasure univ ≤ ENNReal.ofReal
    (2 * Real.pi) := by
  have hf : SmoothOn 1 (stretch s.δ N) univ := fun x _ => (s.localDiffeomorphismAt_stretch N x).smoothAt.of_le le_top
  have hc : ChangeOfVariables (s.pulledMetric N).volumeMeasure s.m.volumeMeasure (stretch s.δ N) univ (fun _ => 1) :=
    Riemannian.cov_pullWithin rfl uniqueDiffOnLeaves_univ .univ hf (injective s.pos s.three_mul_lt_width N).injOn _
  calc
    _ = s.m.volumeMeasure (stretch s.δ N '' univ) := by rw [hc.measure_image]; simp
    _ ≤ s.m.volumeMeasure {x | 0 < boundary x} := MeasureTheory.measure_mono (image_subset_iff.mpr
      fun x _ => s.inside N x)
    _ ≤ _ := s.ideal.vol

public lemma pulledMetric_bulk {x : Pants} (hx : 3 * s.δ < boundary x) :
    s.pulledMetric N x = s.m x := by
  have he : stretch s.δ N =ᶠ[𝓝 x] id := by
    filter_upwards [continuous_boundary.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    exact stretch_bulk s.pos N hy.le
  refine ContinuousLinearMap.ext fun u => ContinuousLinearMap.ext fun v => ?_
  change s.m (stretch s.δ N x) (diff (stretch s.δ N) x u) (diff (stretch s.δ N) x v) = _
  rw [he.eq_of_nhds, diff_congr he, diff_id]
  rfl

public lemma pulledMetric_cuff (i : Fin 3) {z : ℝ × ℝ}
    (hz : |z.1| < width) (hr : z.1 < s.ρ)
    (u v : ℝ × ℝ) :
    (s.pulledMetric N).pull (cuffL i) z u v =
      (logarithmicSpeed s.δ z.1 * (1 + N * relativeGain s.δ z.1)) ^ 2 * u.1 * v.1 +
      stretchedRadius s.δ N z.1 ^ 2 * u.2 * v.2 := by
  let F : ℝ × ℝ → ℝ × ℝ := Prod.map (stretchedRadius s.δ N) id
  -- Commuting square and its differential
  have he : stretch s.δ N ∘ cuffL i =ᶠ[𝓝 z] cuffL i ∘ F := by
    filter_upwards [continuousAt_fst.abs.eventually (eventually_lt_nhds hz)] with y hy
    exact stretch_cuffL N i hy
  have hrad : LocalDiffeomorphismAt 1 (stretchedRadius s.δ N) z.1 := (localDiffeomorphismAt_stretchedRadius s.pos N _).of_le le_top
  have hF : LocalDiffeomorphismAt 1 F z := hrad.prodMap LocalDiffeomorphismAt.id
  have hw : |(F z).1| < width := stretchedRadius_width s.pos s.three_mul_lt_width N hz
  have hd := diff_congr he
  rw [diff_comp ((s.localDiffeomorphismAt_stretch N _).smoothAt.of_le le_top) ((cuffL_localDiffeomorphismAt i hz).smoothAt.of_le le_top),
    diff_comp ((cuffL_localDiffeomorphismAt i hw).smoothAt.of_le le_top) hF.smoothAt] at hd
  have hp := stretchedRadius_pos (p := z.1) s.pos N
  calc
    _ = s.m.pull (cuffL i) (F z) (diff F z u) (diff F z v) := by
      change s.m ((stretch s.δ N ∘ cuffL i) z)
        ((diff (stretch s.δ N) _ ∘L diff (cuffL i) z) u)
        ((diff (stretch s.δ N) _ ∘L diff (cuffL i) z) v) = _
      rw [he.eq_of_nhds, hd]
      rfl
    _ = cuspMetric (F z) (diff F z u) (diff F z v) := by
      rw [s.cuff i (F z) hp (stretchedRadius_lt s.pos N s.small.le hr)]
    _ = _ := by
      have df (w : ℝ × ℝ) :
          diff F z w = (deriv (stretchedRadius s.δ N) z.1 * w.1, w.2) := by
        unfold F
        rw [diff_prodMap hrad.smoothAt smoothAt_id, diff_id, diff_selfModel, ← fderiv_eq_deriv_mul]
        rfl
      rw [df, df, cuspMetric_apply, deriv_stretchedRadius s.pos]
      simp only [F, Prod.map_fst]
      field_simp

end StretchData
end Yamabe.LowerBound.CuspStretch

end

end OAI
