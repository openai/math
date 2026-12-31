module

public import OAI.NumberTheory.Langlands.LatticeModifications.Period.Defs
public import OAI.NumberTheory.Langlands.AdeleRat
import OAI.NumberTheory.Langlands.LatticeModifications.Period.Whole

/-!
# Period of an adelic matrix

Column convention. At infinity the physical map is the **inverse** matrix.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Period

open Matrix Filter

variable {ι : Type} [Fintype ι] [DecidableEq ι]

def fromAdele (g : GL ι (Adele ℚ)) : Period ι where
  real := (GeneralLinearGroup.map Adele.real g)⁻¹
  fin p _ := GeneralLinearGroup.map (Adele.padic p) g
  restricted := by
    have whole (a : GL ι (Adele ℚ)) :
        ∀ᶠ p in cofinite, ∀ [Fact p.Prime], Whole (GeneralLinearGroup.map (Adele.padic p) a) := by
      have good : ∀ᶠ p in cofinite, ∀ i j, ∀ [Fact p.Prime], ‖Adele.padic p (a i j)‖ ≤ 1 :=
        eventually_all.mpr (fun _ => eventually_all.mpr (fun _ => Adele.eventually_padic _))
      exact good.mono (fun _ h _ i j => h i j)
    filter_upwards [whole g, whole g⁻¹] with p h h'
    intro _
    rw [← same_iff_lat_eq]
    constructor
    · rw [mul_one, ← map_inv]
      exact h'
    · rw [inv_one, one_mul]
      exact h

end OAI.NumberTheory.Langlands.LatticeModifications.Period
