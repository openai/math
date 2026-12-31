module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Civil
public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window.Notch
import OAI.NumberTheory.Langlands.AFBasic

/-!
# Unrestricted slit in any civil window
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window
open PIT

variable {a : Armor} {w : Window a} (h : w.Civil) {W : ℝ}

include h

lemma fullNotch (hw : 0 < W) : w.Notch W W (.id _) where
  compatible X E := ((a.lamp (w.view W)).eye.active.wr_aid X E).symm
  reads X := by
    dsimp only [AT.id]
    rw [Mor.range_aid,Sb.rk_top,div_self hw.ne',one_mul]
    rfl
  aligned e le S v X := by
    rw [(h.civil hw le).zero (by simp : W-W ≤ 0)]
    dsimp only [Lamp.Shade.Reduces, AT.id]
    rw [Mor.range_aid,Mor.range_aid,Mor.push_top,(v.epic _).range, AF.sub_top]

lemma full_slit {I : Type} [Serre.Available.{0}] (U : UFrame I) (hw : 1 ≤ W) :
    AT.id _ ∈ w.slits W U := by
  refine ⟨W,⟨hw,le_rfl⟩,_,fullNotch h (zero_lt_one.trans_le hw),?_⟩
  ext X
  exact (Heart.plan U _).map_aid X

end OAI.NumberTheory.Langlands.LatticeModifications.Lander.Window
