module

public import OAI.NumberTheory.Langlands.FundamentalCurve.WindowRoll
public import OAI.NumberTheory.Langlands.FundamentalCurve.Tide
public import OAI.NumberTheory.Langlands.PPLengthBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.Roll.RollBridge

/-!
# The one-sided estimate via wide tapes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.RollFlow

open MeasureTheory Filter

variable {C : Ac} [Tensor C] {S : WireSys C}
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {T : C} {q : Ω → RankPP C}
variable {F : RollFlow S T μ q}

/-- Traveling provides a one-sided PP simulation; sharp pairs therefore
generate a sharp simulation. -/
def Strong.tide (h : F.Strong) : Tide μ (S.toRankPP.pull (tRight T)) q where
  base := F.base
  r := F.r
  r_pos := h.r_pos
  reaches := F.Travels
  sup := by
    intro _ _ _ _ _ h₁ h₂ ε hε
    filter_upwards [h.sound, h₁ _ (half_pos hε), h₂ _ (half_pos hε)] with R s hx hy
    exact (hx.sup s hy).mono (by linarith only)
  inf := by
    intro _ _ _ _ _ h₁ h₂ ε hε
    filter_upwards [h.sound, h₁ _ (half_pos hε), h₂ _ (half_pos hε)] with R s hx hy
    exact (hx.inf s hy).mono (by linarith only)
  map := by
    intro _ _ f _ _ hx ε hε
    filter_upwards [h.sound, hx ε hε] with R s hx
    exact hx.map s f
  pre := by
    intro _ _ f _ _ hx ε hε
    filter_upwards [h.sound, hx ε hε] with R s hx
    exact hx.pre s f
  credit := by
    intro X a u ha ε he
    have hp : 0 < 2 + 2*F.r := by linarith only [h.r_pos]
    have hd := div_pos he hp
    have := h.ne
    obtain ⟨R,hs,hc,hl,hb⟩ := (h.sound.and ((h.closed X _ hd).and
      ((h.lower X _ hd).and (ha _ hd)))).exists
    obtain ⟨g, i, c, bg⟩ := hb.credit hs hc h.r_pos hl
    rw [mul_div_cancel₀ _ hp.ne'] at bg
    exact ⟨g,i,c,bg⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.RollFlow
