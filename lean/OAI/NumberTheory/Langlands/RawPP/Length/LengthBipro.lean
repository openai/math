module

public import OAI.NumberTheory.Langlands.PPLength
public import OAI.NumberTheory.Langlands.BiproDefs
import OAI.NumberTheory.Langlands.CutsGap
import OAI.NumberTheory.Langlands.PP.CutsBasic
import OAI.NumberTheory.Langlands.AbelBipro
import Mathlib.Data.Fintype.BigOperators

/-!
# Total length of finite biproducts
-/

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {G : Type} [AddCommGroup G] {P : PP C} (L : P.Length G)

theorem top_iso {X Y : C} (e : IsoA X Y) :
    L (⊤ : P.pred X) = L (⊤ : P.pred Y) := by
  rw [← L.map_iso_hom e, P.map_hom_top]

theorem top_bip (X Y : C) :
    L (⊤ : P.pred (bip X Y)) = L (⊤ : P.pred X) + L (⊤ : P.pred Y) := by
  rw [← L.prod, RawPP.prod, P.pre_top, P.pre_top, inf_top_eq]

theorem top_isZero {X : C} (h : IsZeroA X) : L (⊤ : P.pred X) = 0 := by
  rw [← P.map_aid ⊤, show aid X = 0 from h, P.map_zero, L.bot]

theorem top_bipro {ι : Type*} [Fintype ι] (X : ι → C) :
    L (⊤ : P.pred (bipro X)) = ∑ i, L (⊤ : P.pred (X i)) := by
  revert X
  refine Fintype.induction_empty_option (P := fun α _ => ∀ X : α → C,
    L (⊤ : P.pred (bipro X)) = ∑ i, L (⊤ : P.pred (X i))) ?_ ?_ ?_ ι
  · intro α β _ e ih X
    let := Fintype.ofEquiv β e.symm
    rw [← L.top_iso (bipro.reindex X e), ih]
    exact Equiv.sum_comp e (fun i => L (⊤ : P.pred (X i)))
  · intro X
    rw [Fintype.sum_empty]; exact L.top_isZero (bipro.isZero_of_empty X)
  · intro α _ ih X
    let Y := fun i => X (some i)
    let e : IsoA (bip (X none) (bipro Y)) (bipro X) :=
      (BiproData.option X (biproData Y)).iso
    rw [← L.top_iso e, L.top_bip, ih, Fintype.sum_option]

end OAI.NumberTheory.Langlands.RawPP.Length

