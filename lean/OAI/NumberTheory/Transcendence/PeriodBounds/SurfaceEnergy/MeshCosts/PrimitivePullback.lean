module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.SignedBounds
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.IsometricTargets
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.HolderEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceCosts

/-!
# Drawing coins
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

universe u v
variable {X : Type u} [MetricSpace X] [WSpace X] [Space X]
    [CompleteSpace X] [Nonempty X] [DiskSpace X] [PureSpace X]
    {Y : Type v} [MetricSpace Y] [WSpace Y] [Space Y]
    [CompleteSpace Y] [Nonempty Y] [DiskSpace Y] [PureSpace Y]
    [CuspComparison.{u}] [Scale.{u,v}] [FieldRecovery.Arch.{u,v}] [Satin.{u}]

lemma ScaledEmbedding.coin {D : Form Y} {e : X → Y} {r}
    (h : ScaledEmbedding e r) (hw : WMap e) (hD : Coin D) :
    Coin (drawn D e r) := by
  refine ⟨h.isLocal hD.toLocal, ⟨(as_faces (h.isLocal hD.toLocal)).bound,?_⟩⟩
  intro _ _ _ _ _ _ M g _ hp F f L hf hF
  have := hp.toPresents.compact
  have hold := Satin.hold hp F (fun i => patch_eq (hf i) (hF i).symm)
  have hc : (SurfaceEnergy.cost F).toReal = r^2 * (SurfaceEnergy.cost (e ∘ F)).toReal := by
    rw [FieldRecovery.Arch.similarity hold e r⁻¹ (by exact inv_pos.mpr h.pos)
      (by intro x y; rw [h.dist_eq, inv_mul_cancel_left₀ h.pos.ne']) hw,
      ENNReal.toReal_mul, ENNReal.toReal_ofReal (sq_nonneg _), inv_pow,
      mul_inv_cancel_left₀ (pow_ne_zero _ h.pos.ne')]
  have eq := hD.closed hp (e ∘ F) (f := fun i => e ∘ f i)
    (fun i => h.lip.comp_lipschitzOnWith (hf i)) (fun i _ hz => congrArg _ (hF i hz))
  have he : MeshGluing.charge g f = r^2 * MeshGluing.charge g (fun i => e ∘ f i) := by
    unfold MeshGluing.charge
    rw [← tsum_mul_left]
    exact tsum_congr fun _ => h.energy_eq ..
  rw [he, hc, ← mul_sub, ← eq, ← tsum_mul_left]
  refine tsum_congr fun _ => ?_
  simp [old, Form.total, drawn, integral_const_mul, mul_left_comm]

lemma ScaledEmbedding.valid [BoundaryRecovery.{v}] [SurfaceValidity.{u}]
    {D : Form Y} {e : X → Y} {r}
    (h : ScaledEmbedding e r) (hw : WMap e) (hD : D.Valid) :
    (drawn D e r).Valid :=
  SurfaceValidity.valid (h.coin hw (BoundaryRecovery.coin hD))

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
