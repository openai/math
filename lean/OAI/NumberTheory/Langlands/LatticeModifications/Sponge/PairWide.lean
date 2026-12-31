module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.Strait

/-! Widths meet in a strait. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Sponge
open PIT Supply Cuisine Tide Stereo

lemma pair_wide {t : Twin} {σ : Strait t} (h : σ.Sound)
    {x y : Qty} (hx : σ.left.Wide x) (hy : σ.right.Wide y) : σ.Wide (x+y) := by
  refine h.wide ?_ (fun i => add_nonneg (hx.1.nonneg i) (hy.1.nonneg i))
    (hx.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_right (hy.1.nonneg _))))
    (hy.2.trans_le (Rat.cast_le.mpr (le_add_of_nonneg_left (hx.1.nonneg _))))
  intro i hi
  obtain ⟨a,b⟩ := not_or.mp <| mt Finset.mem_union.mpr hi
  rw [Pi.add_apply, hx.1.supports i a, hy.1.supports i b, add_zero]

end OAI.NumberTheory.Langlands.LatticeModifications.Sponge
