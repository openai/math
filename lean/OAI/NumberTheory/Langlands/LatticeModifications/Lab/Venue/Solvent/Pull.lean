module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
public import OAI.NumberTheory.Langlands.BUP.Map
import OAI.NumberTheory.Langlands.BUP.Via

/-!
# Pulling pooled fees
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

variable {J : Type} {U' : UFrame J} {W : J → Venue L}
    {y : ∀ j, (W j).C.Obj → ℂ}

namespace Solvent

variable [BookLaw] (hx : Solvent U V x) (hy : Solvent U' W y)
include hx hy

set_option backward.isDefEq.respectTransparency.types false in
lemma via {f} (hf : Tendsto f U'.f U.f)
    {g : ∀ j, (V (f j)).C ⟶ (W j).C} {F}
    (t : (Catalog.family U V).bup.Via (Catalog.family U' W).bup f g F)
    (h : ∀ᶠ j in U'.f, (g j).pull (y j) = x (f j)) :
    F.pull (pool U' W y) = pool U V x := by
  rw [← F.collect_one]
  apply t.collect hx.valid hy.valid hx.summable hy.summable hf one_ne_zero tendsto_const_nhds
  simpa

omit hx in
lemma bill_square {A B : Venue L}
    {E : A.C ⟶ B.C} {F : A.C ⟶ (mix U V).C} {G : B.C ⟶ (mix U' W).C}
    {H : (mix U V).C ⟶ (mix U' W).C} (h : F ≫ H = E ≫ G)
    (e : H.pull (pool U' W y) = pool U V x) :
    E.pull (bill U' W G y) = bill U V F x := by
  rw [hy.bill_comp h.symm]
  unfold bill
  rw [hy.charge.pull_comp, e]

end Solvent
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
