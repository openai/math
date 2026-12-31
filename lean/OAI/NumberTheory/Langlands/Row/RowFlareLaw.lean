module

public import OAI.NumberTheory.Langlands.Row.RowFlare
public import OAI.NumberTheory.Langlands.VelocityTensor
public import OAI.NumberTheory.Langlands.ScoreProd2
import OAI.NumberTheory.Langlands.Score.ScoreAffine
import OAI.NumberTheory.Langlands.Row.FBLMSCellOps
import OAI.NumberTheory.Langlands.VelocityLaws
import OAI.NumberTheory.Langlands.BTMetric.FarSup
import OAI.NumberTheory.Langlands.Score2.ScoreBT
import OAI.NumberTheory.Langlands.RankedMoments
import OAI.NumberTheory.Langlands.CAT0IsometricInheritance
import OAI.Geometry.Langlands.RelativeDisplacement
import OAI.NumberTheory.Langlands.CAT0Ray

public section

namespace OAI.NumberTheory.Langlands.Row

open CategoryTheory.Langlands Geometry.Langlands Langlands
open _root_.Filter Topology
universe u
variable [GenericKit.{u}] [VelocityKit.{u}] [LMS.CompletionTheory.{u}]
variable {C : Ac.{u}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C]
variable (A : Row (FB C))

variable (s z : Score2 (Sb (gen C A.obj)))

theorem asCell_flare (t : ℝ) :
    A.asCell (A.flare s t) = ((LForm.base _).velocity s).ray 0 t :=
  A.asCellOrder.apply_symm_apply _

theorem flare_zero (t : ℝ) : A.flare 0 t = 0 := by
  apply A.asCell.injective
  simp [asCell_flare]

theorem flare_begin : A.flare s 0 = 0 := by
  apply A.asCell.injective
  simp [asCell_flare]

theorem flare_mono (t : ℝ) : Monotone fun s => A.flare s t := by
  intro _ _ h
  rw [← A.asCell_le, asCell_flare, asCell_flare]
  exact LForm.mono_velocity_ray h le_rfl t

theorem dist_flare {t r : ℝ} (ht : 0 ≤ t) (hr : 0 ≤ r) :
    dist (A.flare s t) (A.flare s r) = |t-r| * (dist s 0 / √(A.dim)) := by
  rw [← mul_div_assoc, eq_div_iff (Real.sqrt_pos.2 A.dim_pos).ne',
    mul_comm, ← dist_asCell, asCell_flare, asCell_flare, Tits.dist_ray _ _ ht hr]
  rw [← LForm.velocity_zero (LForm.base A.obj), IsometryEquiv.dist_eq]


theorem recession_flare : Tendsto (fun t => dist (A.flare s t) (A.flare z t) / t)
    atTop (𝓝 (dist s z / √(A.dim))) := by
  have : CAT0 (LForm.base A.obj).Cell :=
    A.cellIso.isometry.cat_of_convex_range (by
      rw [Set.range_eq_univ.mpr A.cellIso.surjective]
      intro x _ y _ t _ _; trivial)
  have h := (((LForm.base A.obj).velocity s).tendsto_ratio
    ((LForm.base A.obj).velocity z) 0 0).div_const √(A.dim)
  rw [IsometryEquiv.dist_eq] at h
  refine h.congr' ?_
  filter_upwards with t
  rw [← asCell_flare, ← asCell_flare, dist_asCell]
  have := Real.sqrt_pos.2 A.dim_pos
  field_simp

theorem joint_flare : Tendsto
    (fun t => dist (A.flare s t ⊔ A.flare z t) (A.flare (s ⊔ z) t) / t)
    atTop (𝓝 0) :=
  BTMetric.sup_tendsto (A.flare_mono) (A.recession_flare) _ _

theorem rk_flare {t : ℝ} (ht : 0 ≤ t) :
    A.dim * rk (A.flare s t) = t * s.mean := by
  have h := integral_displacement (A.asCell 0) (A.asCell (A.flare s t))
  rw [rk_asCell, rk_asCell, (FB.system C).rk_zero, mul_zero, sub_zero] at h
  rw [asCell_flare, asCell_zero, LForm.velocity_displacement] at h
  rw [← h]
  exact Score.mean_scale _ ht

variable {A} {B : Row (FB C)}

theorem flare_act (i : A.Iso B) (r : Score2 (Sb (gen C B.obj)))
    (h : ∀ u a, ((gen C).iso i.toIsoA).hom a ∈ r.ge u ↔ a ∈ s.ge u)
    {t : ℝ} (ht : 0 < t) :
    B.flare r t = (FB.system C).act i (A.flare s t) := by
  apply B.asCell.injective
  apply EBT.Cell.ext
  rw [val_asCell_act, asCell_flare, asCell_flare, LForm.velocity_ray_val, LForm.velocity_ray_val]
  have h0 := val_asCell_act i 0
  rw [(FB.system C).act_zero, asCell_zero, asCell_zero] at h0
  rw [h0]
  apply CForm.advance_reframe
  intro u a
  simpa [Score.ge_scale _ ht] using h (u / t) a


theorem flare_sum (h : A.Same B) (r : Score2 (Sb (gen C B.obj)))
    {t : ℝ} (ht : 0 < t) :
    h.sum.flare (s.prod r) t = (FB.system C).sum h (A.flare s t) (B.flare r t) := by
  apply h.sum.asCell.injective
  apply EBT.Cell.ext
  rw [val_asCell_sum, asCell_flare, asCell_flare, asCell_flare,
    LForm.velocity_ray_val, LForm.velocity_ray_val, LForm.velocity_ray_val]
  have h0 := val_asCell_sum h 0 0
  rw [(FB.system C).sum_zero_zero, asCell_zero, asCell_zero, asCell_zero] at h0
  have eq : (s.prod r).scale t = (s.scale t).prod (r.scale t) := by
    ext
    simp [Score.ge_scale _ ht]
  rw [h0, eq]
  exact CForm.advance_sum ..

theorem flare_mul (r : Score2 (Sb (gen C B.obj))) {t : ℝ} (ht : 0 < t) :
    (A * B).flare (FG.tensorFlag s r) t = (FB.system C).mul (A.flare s t) (B.flare r t) := by
  apply (A * B).asCell.injective
  apply EBT.Cell.ext
  rw [val_asCell_mul, asCell_flare, asCell_flare, asCell_flare,
    LForm.velocity_ray_val, LForm.velocity_ray_val, LForm.velocity_ray_val]
  have h0 := val_asCell_mul (A := A) (B := B) 0 0
  rw [(FB.system C).mul_zero_zero, asCell_zero, asCell_zero, asCell_zero] at h0
  erw [h0, FG.tensorFlag_scale _ _ ht]
  exact CForm.advance_tensor ..

end OAI.NumberTheory.Langlands.Row
