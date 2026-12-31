module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.GermSpecAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Laws
import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.RankLaws
import OAI.NumberTheory.Langlands.Profile.Translate
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Closing the germ inclusion
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower

open scoped Ac

open ArithmeticIntersections

open Filter Topology _root_.MeasureTheory TimeGroup

variable {K : Type} [Group K] [TopologicalSpace K] [MeasurableSpace K] [BorelSpace K]
  [IsTopologicalGroup K] [CompactSpace K]
variable [GermSpecAPI] {R : Arith} {P : PrimePlaces R} {γ : ReturnGerm P}
  {k : KernelSource R K} {m w : ℝ}

open scoped RankMetric

private lemma tendsto_bar_right (hk : k.RankLaws) (hg : γ.Good) (hw : 0 ≤ w)
    {F : ℕ → Profile K} {f : Profile K} (hf : Tendsto F atTop (𝓝 f))
    (z : ℝ → TimeGroup K) (b : ℝ) :
    Tendsto (fun n => γ.bar (k.T w) b (fun x => k.ker w ((F n).right (z x)))) atTop
      (𝓝 (γ.bar (k.T w) b (fun x => k.ker w (f.right (z x))))) := by
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ => dist_nonneg)
    (g := fun n => max b 0 * (k.mult * dist (F n) f)) (fun n => ?_) ?_
  · refine (hg.dist_bar_le ..).trans (mul_le_mul_of_nonneg_left ?_ (le_max_right ..))
    simp_rw [dist_eq_rdist]
    refine le_of_tendsto (γ.tendsto_rdist ..) (Eventually.of_forall fun i => ?_)
    simpa only [← dist_eq_rdist, Profile.dist_right] using
      hk.dist_ker_le hw ((F n).right (z i.1)) (f.right (z i.1))
  · simpa using ((tendsto_iff_dist_tendsto_zero.mp hf).const_mul k.mult).const_mul (max b 0)

private lemma projects_limit {A : R.Bundle} {b c : ℝ} {X Y Z : ℝ → A.Cut}
    {U V W : ℕ → ℝ → A.Cut}
    (hx : Tendsto (fun n => γ.bar A b (U n)) atTop (𝓝 (γ.bar A b X)))
    (hy : Tendsto (fun n => γ.bar A b (V n)) atTop (𝓝 (γ.bar A b Y)))
    (hz : Tendsto (fun n => γ.bar A c (W n)) atTop (𝓝 (γ.bar A c Z)))
    (h : ∀ n, γ.Projects A b c (U n) (V n) (W n)) :
    γ.Projects A b c X Y Z := by
  have hp : LipschitzWith 1 (γ.project A b c) := by
    apply LipschitzWith.of_dist_le_mul
    simpa only [dist_eq_rdist, NNReal.coe_one, one_mul] using (γ.project_gc A b c).rdist_l_le
  simp only [γ.projects_iff] at h ⊢
  exact le_of_tendsto_of_tendsto' ((hp.continuous.tendsto _).comp (hx.inf_nhds hy)) hz h

theorem layerContact_limit (hk : k.RankLaws) (hg : γ.Good) (hw : 0 ≤ w)
    {l H a t r : ℝ} {z : TimeGroup K}
    (U : Profile.Cell K) (V : ℕ → Profile.Cell K)
    (hc : ∀ n, k.LayerContact γ m z w l H (V n) a t r)
    (ht : ∀ s, Tendsto (fun n => (V n).layer s) atTop (𝓝 (U.layer s))) :
    k.LayerContact γ m z w l H U a t r := by
  let b := m * (H * (a + t))
  let c := m * (l * r)
  let hi (d : ℝ) (W : Profile.Cell K) (_ : ℝ) := k.ker w (W.layer d)
  let lo (d : ℝ) (W : Profile.Cell K) (x : ℝ) := k.ker w ((W.layer d).right (z⁻¹ * tauBack x))
  have hh (b d) : Tendsto (fun n => γ.bar (k.T w) b (hi d (V n))) atTop
      (𝓝 (γ.bar (k.T w) b (hi d U))) := by
    simpa [hi] using tendsto_bar_right hk hg hw (ht d) (fun _ => 1) b
  have hl (b d) : Tendsto (fun n => γ.bar (k.T w) b (lo d (V n))) atTop
      (𝓝 (γ.bar (k.T w) b (lo d U))) :=
    tendsto_bar_right hk hg hw (ht d) (fun x => z⁻¹ * tauBack x) b
  exact ⟨projects_limit (hh b a) (hl b t) (hh c (a+t-r)) (fun n => (hc n).1),
    projects_limit (hh b a) (hl b t) (hl c (a+t-r)) (fun n => (hc n).2)⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
