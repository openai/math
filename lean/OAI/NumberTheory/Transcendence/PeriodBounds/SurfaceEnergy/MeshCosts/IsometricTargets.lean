module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.EnergyEstimates
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.ScaledPrimitives

/-!
# Drawing in another target
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
open SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel CAT Set MeasureTheory MetricMesh
open scoped NNReal

open Filter

universe u v
variable {X : Type u} {Y : Type v} [MetricSpace X] [MetricSpace Y] {e : X → Y}

lemma loc_post {s : Set ℂ} {f : ℂ → X} (hf : LocallyLipschitzOn s f)
    {L} (he : LipschitzWith L e) : LocallyLipschitzOn s (e ∘ f) := by
  intro x hx
  obtain ⟨C,t,ht,lip⟩ := hf hx
  exact ⟨_,_,ht, he.comp_lipschitzOnWith lip⟩

lemma Thick.post {f : ℂ → X} (hf : Thick f) {L} (he : LipschitzWith L e) :
    Thick (e ∘ f) := by
  obtain ⟨_,hf⟩ := hf
  exact ⟨_,he.comp_lipschitzOnWith hf⟩

lemma draws_one (he : Isometry e) : ScaledEmbedding e 1 :=
  ⟨zero_lt_one, fun x y => by rw [he.dist_eq, one_mul]⟩

namespace ScaledEmbedding

variable {D : Form Y} {r : ℝ} (h : ScaledEmbedding e r)
include h

lemma lip : LipschitzWith r⁻¹.toNNReal e := by
  refine LipschitzWith.of_dist_le_mul fun x y => ?_
  rw [Real.coe_toNNReal _ (inv_nonneg.mpr h.pos.le), h.dist_eq, inv_mul_cancel_left₀ h.pos.ne']

variable [Scale.{u,v}]

lemma energy_eq (g) (f : ℂ → X) (s) :
    energy g f s = r ^ 2 * energy g (e ∘ f) s := by
  unfold energy
  rw [← integral_const_mul, funext (Scale.dir h g f)]

lemma isLocal (hD : D.Local) : (drawn D e r).Local where
  aemeasurable _ _ hs hf :=
    (hD.aemeasurable hs (loc_post hf h.lip)).const_mul _
  le s f hs hf := by
    filter_upwards [hD.le hs (loc_post hf h.lip)] with z hz
    rw [drawn, Scale.jac h]
    dsimp
    rw [abs_mul, abs_of_nonneg (sq_nonneg r)]
    exact mul_le_mul_of_nonneg_left hz (sq_nonneg _)
  natural _ _ f g _ hs ht m he hd hf eq := by
    filter_upwards [hD.natural hs ht m he hd (loc_post hf h.lip) (g := e ∘ g)
      (fun _ hz => congrArg _ (eq hz))] with z hz
    simp [drawn,hz,mul_assoc]

lemma faceJ (D : Form Y) (b g) (f : ℂ → X) :
    (drawn D e r).faceJ b g f = r ^ 2 * D.faceJ b g (e ∘ f) := by
  simp only [Form.faceJ, Form.total, drawn, integral_const_mul, mul_add]
  rw [h.energy_eq g f]
  split <;> ring

lemma meshJ (D : Form Y) {ι : Type} (M : Mesh ι) (g) (f : ι → ℂ → X) :
    (drawn D e r).meshJ M g f = r ^ 2 * D.meshJ M g (fun i => e ∘ f i) := by
  simp [Form.meshJ, h.faceJ, tsum_mul_left]

end ScaledEmbedding

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts
