module

public import OAI.Yamabe.Monopole.GaugeAlgebra
public import OAI.Yamabe.Monopole.SpinSD

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

namespace DualityComponents
open scoped RealInnerProductSpace

/-- Gauge node orthogonal projection on self-dual components coordinates. -/
def node (i : Node) : DualityComponents GaugeAlgebra →L[ℝ] DualityComponents GaugeAlgebra :=
    mapL (GaugeAlgebra.node i)

@[simp] theorem node_apply (i : Node) (x : DualityComponents GaugeAlgebra) (a : Fin 3) :
    node i x a = GaugeAlgebra.node i (x a) := rfl

@[simp] theorem node_node (i j : Node) (x : DualityComponents GaugeAlgebra) :
    node i (node j x) = if i = j then node i x else 0 :=
  DualityComponents.ext (fun a => by rw [node_apply, node_apply, GaugeAlgebra.node_node]; split <;> rfl)

theorem sum_node (x : DualityComponents GaugeAlgebra) : ∑ i, node i x = x :=
  DualityComponents.ext (fun a => by simp only [sum_apply, node_apply, GaugeAlgebra.sum_node])

theorem inner_node (i : Node) (x y : DualityComponents GaugeAlgebra) :
    ⟪node i x, y⟫ = ⟪x, node i y⟫ := by
  rw [inner_eq_sum, inner_eq_sum]
  exact Finset.sum_congr rfl (fun _ _ => GaugeAlgebra.inner_node i _ _)

theorem inner_nodes (x y : DualityComponents GaugeAlgebra) :
    ∑ i, ⟪node i x, node i y⟫ = ⟪x, y⟫ := by
  simp only [inner_node, node_node, ↓reduceIte]
  rw [← inner_sum, sum_node]

theorem sum_norm_node_sq (x : DualityComponents GaugeAlgebra) : ∑ i, ‖node i x‖ ^ 2 = ‖x‖ ^ 2 := by
  simpa only [real_inner_self_eq_norm_sq] using inner_nodes x x

end DualityComponents

end Yamabe.Monopole

end

end

end OAI
