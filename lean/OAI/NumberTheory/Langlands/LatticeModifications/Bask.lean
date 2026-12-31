module

public import OAI.NumberTheory.Langlands.LatticeModifications.Feeds
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Chart.Admit

import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import OAI.NumberTheory.Langlands.DG.DMap.DMapBasic

/-!
# Pricing a pencil at a redeemable closed-tube position

In the univariate case landing in the closed tube implies softness.
If that position redeems a price, display it.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open Lab DG Probe

set_option autoImplicit false

variable {ι : Type} {L : Lab ι} {s : Stencil Unit ι} {z : Unit → ℂ}

theorem Lab.Stencil.soft_one (u : z ∈ upper) (hy : s.route z ∈ L.ctube) : s.Soft L z := by
  refine ⟨u, ?_⟩
  have c : Continuous (fun w : Unit → ℂ => (w ()).im) := by fun_prop
  filter_upwards [c.continuousAt.eventually_const_lt (u ())] with w hw
  have f : im w = ((w ()).im / (z ()).im) • im z := by
    funext ⟨⟩
    exact (div_mul_cancel₀ _ (u ()).ne').symm
  rw [mem_ctube, s.im_route] at hy ⊢
  rw [f, map_smul]
  exact hy.smul (div_pos hw (u ())).le

variable {M : Metal} {V : Venue L}


theorem Light.Softly.display [PricingAPI] {d : Unit → ℕ} {j : Light V.C M d} {q : ι → ℂ}
    {k : ℕ} (h : Light.Softly V j s 1) (b : V.P.Bench k)
    (r : V.P.Redeems (s.route z) q) (u : z ∈ upper) (hy : s.route z ∈ L.ctube)
    (m : M.Good) :
    (V.P.price q).Display (M.tariff m d z) j.h := by
  suffices i : Light.Pays V j q z 1 from DMap.shows_one.mp ((i.glows b r.mem).shows m)
  have o := h (Stencil.soft_one u hy)
  exact ⟨o.pos, fun m' X => by rw [← r.fare]; exact o.fare m' X⟩

end OAI.NumberTheory.Langlands.LatticeModifications
