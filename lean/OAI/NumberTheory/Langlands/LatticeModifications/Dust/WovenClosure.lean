module

public import OAI.NumberTheory.Langlands.LatticeModifications.ChartKit
public import OAI.NumberTheory.Langlands.LatticeModifications.Furnace
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Stencil
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Light
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Descend
import OAI.NumberTheory.Langlands.LatticeModifications.Dust.Loft
import OAI.NumberTheory.Langlands.LatticeModifications.Book.TensorBookValid

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Dust

open Supply

theorem chartKit : ChartKit := by
  refine ⟨chart_law, firm_law _ _, ?_⟩
  intro N _ w T n v
  apply Tray.weaveBook_valid_of_col n v
  exact ((v.book.pull n.takes_base).tensor
    (v.rotor.strong.toValid.pull n.takes_dust)).copies T.dust T.dust_mono T.dust_empty

theorem furnaceKit : FurnaceKit := by
  refine ⟨⟨pad_law, Furnace.testSet_countable, Furnace.same_mill, Furnace.same_padded, ?_⟩⟩
  intro L r l B z v
  refine ⟨l.light B z v, l.light_padded (fun _ _ _ ha hb => ha.tensor hb) B z v⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Dust
