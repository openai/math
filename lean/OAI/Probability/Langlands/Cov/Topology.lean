module

public import OAI.Probability.Langlands.Cov.Scale
public import Mathlib.Topology.Algebra.Group.Units

/-!
# Covariance continuity
-/

@[expose] public section

noncomputable section

namespace OAI.Probability.Langlands.Cov

open scoped Matrix

variable {ι κ : Type*} [Fintype ι] [DecidableEq ι]

instance : ContinuousSMul (Frame ι) (Point ι) := by
  constructor
  rw [Point.isEmbedding_val.continuous_iff]
  simp only [Function.comp_def, Point.val_smul]
  fun_prop

open scoped Matrix.Norms.Frobenius NumberTheory.Langlands.Matrix.Norms.Frobenius in
theorem Frame.isEmbedding_val :
    Topology.IsEmbedding (Units.val : Frame ι → Matrix ι ι ℂ) :=
  Units.isOpenEmbedding_val.isEmbedding

@[fun_prop] theorem continuous_pow :
    Continuous (fun p : Point ι × ℝ ↦ pow p.1 p.2) := by unfold pow; fun_prop

@[fun_prop] theorem continuous_root : Continuous (root (ι := ι)) :=
  continuous_pow.comp (continuous_id.prodMk continuous_const)

@[fun_prop] theorem Point.continuous_frame : Continuous (frame (ι := ι)) :=
  Frame.isEmbedding_val.continuous_iff.mpr (continuous_val.comp continuous_root)

variable {X : Type*} [TopologicalSpace X]

@[fun_prop] theorem continuous_dist_comp {p q : X → Point ι}
    (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x ↦ dist (p x) (q x) := by
  simp only [dist_eq]
  fun_prop

instance : ContinuousInv (Point ι) := by
  constructor
  have h : ∀ P : Point ι, P⁻¹ = exp (-log P) := by simp
  simp only [h]
  fun_prop

@[fun_prop] theorem continuous_line_comp {p q : X → Point ι} {s : X → ℝ}
    (hp : Continuous p) (hq : Continuous q) (hs : Continuous s) :
    Continuous fun x ↦ line (p x) (q x) (s x) := by
  unfold line pow
  fun_prop

@[fun_prop] theorem continuous_logVol : Continuous (logVol (ι := ι)) := by
  simp_rw [show logVol = fun P : Point ι ↦ (log P).tr from funext logVol_eq_trace]
  unfold Herm.tr
  fun_prop

omit [DecidableEq ι] [Fintype ι] in
@[fun_prop] theorem continuous_scale_comp {p : X → Point ι} {s : X → ℝ}
    (hp : Continuous p) (hs : Continuous s) :
    Continuous fun x ↦ scale (s x) (p x) := by
  rw [Point.isEmbedding_val.continuous_iff]
  simp only [Function.comp_def, val_scale]
  fun_prop

open scoped Topology
open Filter

theorem tendsto_iff_dist {α : Type*} {f : α → Point ι} {P : Point ι} {l : Filter α} :
    Tendsto f l (𝓝 P) ↔ Tendsto (fun x ↦ dist (f x) P) l (𝓝 0) := by
  constructor
  · intro h
    rw [← P.dist_self]
    exact ((continuous_dist_comp continuous_id continuous_const).tendsto P).comp h
  · intro h
    have hg : Tendsto (fun x ↦ log (P.frame⁻¹ • f x)) l (𝓝 0) :=
      tendsto_zero_iff_norm_tendsto_zero.mpr <|
        show Tendsto (fun x ↦ dist P (f x)) _ _ from by
          simpa only [Point.dist_comm _ P] using h
    have hc : Continuous (fun H : Herm ι ↦ P.frame • exp H) := by fun_prop
    simpa [Function.comp_def] using (hc.tendsto 0).comp hg

theorem isCompact_ball (P : Point ι) (r : ℝ) : IsCompact {Q | dist P Q ≤ r} := by
  let f := fun H : Herm ι ↦ P.frame • exp H
  have he : {Q | dist P Q ≤ r} = f '' Metric.closedBall 0 r := by
    ext Q
    simp only [Set.mem_ofPred, Set.mem_image, Metric.mem_closedBall, dist_zero_right, dist_eq]
    constructor
    · exact fun h ↦ ⟨_, h, by simp [f]⟩
    · rintro ⟨H,h,rfl⟩
      simpa [f] using h
  rw [he]
  exact (isCompact_closedBall ..).image (by unfold f; fun_prop)

omit [DecidableEq ι] in
@[fun_prop] theorem continuous_prod_comp [Fintype κ]
    {p : X → Point ι} {q : X → Point κ} (hp : Continuous p) (hq : Continuous q) :
    Continuous fun x ↦ (p x).prod (q x) := by
  rw [Point.isEmbedding_val.continuous_iff]
  simp only [Function.comp_def, Point.val_prod]
  fun_prop

end OAI.Probability.Langlands.Cov
