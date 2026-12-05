module

public import OAI.Yamabe.Gauge.FiberOperations
import OAI.Yamabe.Monopole.ChiralActionFaithful
import OAI.Yamabe.Manifolds.MatrixTube
import OAI.Yamabe.Manifolds.MatrixRepresentations

namespace OAI

/-! # Equivariant positive-matrix tube

The positive representation embeds the gauge fiber group into orthogonal matrices.
Apply the matrix tube theorem. Its equivariance for the normalizer gives the
equivariance under conjugation by positive matrices of all of SpinGaugeGroup that we use.
-/

noncomputable section

namespace Yamabe.Gauge.SobolevGaugeGroup.MatrixModel
open Yamabe.Manifolds Yamabe.Monopole
open scoped Yamabe.NormedInstances

private abbrev P := SpinGaugeGroup.pos.toOrthogonal SpinGaugeGroup.norm_pos
private abbrev Q := P.comp SpinGaugeGroup.gauge

private lemma inj : Function.Injective Q := by
  intro g h he
  apply SpinGaugeGroup.gauge_injective
  refine SpinGaugeGroup.rot_pos_ext (by simp) ?_
  exact congrArg (fun e : Spinor ≃ₗᵢ[ℝ] Spinor => (e : Spinor ≃L[ℝ] Spinor)) he

private lemma conj_eq (c : SpinGaugeGroup) (g : GaugeGroup) :
    Q (AdjointGaugeGroup.conj (SpinGaugeGroup.adj c) g) = P c * Q g * (P c)⁻¹ := by
  change P (SpinGaugeGroup.gauge _) = _
  rw [SpinGaugeGroup.gauge_conj, map_mul, map_mul, map_inv]
  rfl

private lemma normalizes (c : SpinGaugeGroup) (g : GaugeGroup) : P c * Q g * (P c)⁻¹ ∈ Set.range Q :=
  ⟨_, conj_eq c g⟩

public theorem nonempty_tube : Nonempty ProjectionNeighborhood := by
  let t := MatrixTube.ofInjective Q inj
  exact ⟨{
    W := t.domain
    isOpen := t.isOpen
    mem := fun g hg => by
      rw [← SpinGaugeGroup.gauge_vert_of_rot_eq_one hg]
      exact t.matrix_mem _
    stable := fun c _ h => t.preserves _ _ (normalizes c) h
    r := SpinGaugeGroup.gauge ∘ t.proj
    smooth := fun _ h => (SpinGaugeGroup.gauge.smooth.comp_smoothAt (t.smooth h)).smoothWithin
    rot := fun _ => SpinGaugeGroup.rot_gauge _
    left := fun g hg => by
      rw [← SpinGaugeGroup.gauge_vert_of_rot_eq_one hg]
      exact congrArg SpinGaugeGroup.gauge (t.left_inv (SpinGaugeGroup.vert g))
    equivariant := fun c _ h => by
      simp only [Function.comp_apply, ← SpinGaugeGroup.gauge_conj]
      refine congrArg SpinGaugeGroup.gauge (inj ?_)
      rw [conj_eq]
      exact t.equivariant _ _ (normalizes c) h
  }⟩

end Yamabe.Gauge.SobolevGaugeGroup.MatrixModel

end

end OAI
