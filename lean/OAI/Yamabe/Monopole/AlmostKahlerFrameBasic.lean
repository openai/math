module

public import OAI.Yamabe.Monopole.AlmostKahlerAdapted
public import OAI.Yamabe.Monopole.AlmostKahlerValidDef
import OAI.Yamabe.Monopole.AlmostKahlerOrbits

namespace OAI

/-! Adaptation from matching a frame, pointwise. -/

set_option autoImplicit false

public section
namespace Yamabe.Monopole.TwistedAlmostKahler
open Manifolds

variable {X E : Type} [TopologicalSpace X] [Space X] [Model X E]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
    {o : Orientation X} {g : Riemannian X} {a : X → TwistedAlmostKahler E}
    {e : Solder X E4} {α : Form X ℝ 1}
    {x : X}

theorem Matches.axis (h : Matches o g a e α x) :
    (a x).axis = {omega (e x), -omega (e x)} := by
  rw [h.data]
  apply axis_ofFrame

theorem Matches.regular_adapted (h : Matches o g a e α x)
    {θ : E →L[ℝ] E4} {r : SO4} (hr : inFrame θ r = e x) :
    Regular (a x) θ ∧ Adapted (a x) θ r := by
  have he : SO4.mat r ∘L e x = θ := by
    rw [← hr]
    simpa using (inFrame_transition θ r 1).symm
  have hi := he ▸ (inv_mat r).comp h.inv
  refine ⟨⟨hi,r, by rw [hr, h.axis]⟩, ?_⟩
  rw [Adapted, hr, h.axis]
  exact Set.mem_insert ..

end Yamabe.Monopole.TwistedAlmostKahler

end

end OAI
