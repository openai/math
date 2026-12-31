module

public import OAI.NumberTheory.Langlands.LatticeModifications.XP.Tar
public import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Algebra.Order.Field.Basic

/-!
# Widths of large sum
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications


namespace XP

open Supply Filter

def highSum (F : Face) : Filter (Col → ℚ) :=
  comap (fun x => ∑ c ∈ F, x c) atTop ⊓ principal {x | F.White x}

theorem highSum_white (F) : ∀ᶠ x in highSum F, F.White x :=
  le_principal_iff.mp (inf_le_right (a := comap _ _) (b := principal _))

theorem highSum_tendsto (F) : Tendsto (fun x => ∑ c ∈ F, x c) (highSum F) atTop :=
  map_le_iff_le_comap.mpr inf_le_left

theorem highSum_live (F) {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) :
    ∀ᶠ x in highSum F, Live F a x b := by
  filter_upwards [highSum_white F, (highSum_tendsto F).eventually (eventually_ge_atTop (b/a))]
    with x hx h
  exact ⟨hx,hb,(div_le_iff₀' ha).mp h⟩

end XP
end OAI.NumberTheory.Langlands.LatticeModifications
