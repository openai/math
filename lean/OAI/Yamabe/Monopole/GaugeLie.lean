module

public import OAI.Yamabe.Monopole.GaugeSmooth
public import OAI.Yamabe.Manifolds.Lie.Exponential

namespace OAI

@[expose] public section

noncomputable section

namespace Yamabe.Monopole

open Manifolds

namespace CoveringGaugeGroup

theorem incl_exp (i : Fin 3) (x : ImaginaryQuaternion) :
    incl i (Lie.exp Sp1 x) = Lie.exp CoveringGaugeGroup (GaugeAlgebra.incl i x) := by
  apply ext
  · intro j; by_cases h : j = i <;> simp [h]
  · simp

theorem circle_exp (x : ℝ) : circle (Lie.exp Circle x) = Lie.exp CoveringGaugeGroup
    (GaugeAlgebra.circle x) := by
  apply ext
  · simp
  · simp

@[simp] theorem dLie_prG (i : Fin 3) : (prG i).dLie = GaugeAlgebra.pr i :=
  SmoothGroupHom.dLie_unique _ _ (pr_exp i)

@[simp] theorem dLie_lastG : lastG.dLie = GaugeAlgebra.last :=
  SmoothGroupHom.dLie_unique _ _ last_exp

@[simp] theorem dLie_inclG (i : Fin 3) : (inclG i).dLie = GaugeAlgebra.incl i :=
  SmoothGroupHom.dLie_unique _ _ (incl_exp i)

@[simp] theorem dLie_circleG : circleG.dLie = GaugeAlgebra.circle :=
  SmoothGroupHom.dLie_unique _ _ circle_exp

end CoveringGaugeGroup

end Yamabe.Monopole

end

end

end OAI
