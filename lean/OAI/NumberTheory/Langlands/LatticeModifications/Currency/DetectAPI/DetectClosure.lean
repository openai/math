module

public import OAI.NumberTheory.Langlands.LatticeModifications.Currency.DetectAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect.DetectEstimate
import OAI.NumberTheory.Langlands.LatticeModifications.Currency.Detect.DetectAssembly
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Propagation of kernel invariance from one grid to all observations of controlled cost
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Currency

theorem DetectAPI.proved : DetectAPI := by
  constructor
  intro S _ _ _ _ x y M _ c bank h b p cost j δ screen i Ω
  let := h.left_complete
  obtain ⟨D, bound⟩ := cost.bound i
  obtain ⟨u, hu⟩ := h.lifts j Ω
  have pos Y : b.screen.grid.Pos (x.w Y) := fun l => (h.left.atom (b.idx l)).pos Y
  have tgt : b.screen.grid.Pos u.tgt := fun l => hu.pos (b.idx l)
  have e := Detect.estimate p bound x.w pos tgt
  have res : Resolves (fun m => x.real.sub (c.ker i j m)) := by
    constructor
    · rw [h.bot, x.real.sub_top]
    · intro a b
      rw [h.sup, h.left.scale.exact.sub_inf]
  obtain ⟨U, a, t⟩ := x.cat.fiber (u.arrow Ω).untri
  exact Detect.kernel_preserved (x.view i) (x.view b.box) x.w u.arrow δ (le_max_right D _) e
    ((x.atom b.box).run _) ((x.atom i).run _) (hu.assembly b.box) (hu.assembly i) res
    (x.cat.packMor a) t.comp (cost.cohom i t) (screen b.shape.box)

end OAI.NumberTheory.Langlands.LatticeModifications.Currency
