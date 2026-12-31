module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue.Solvent
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Slab
import OAI.NumberTheory.Langlands.BUP.Via

/-!
Cost continuity through a slab with no scaling.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue

open Filter CategoryTheory

variable {I ι : Type} {L : Lab ι} {U : UFrame I} {V : I → Venue L}
    {x : ∀ i, (V i).C.Obj → ℂ}

namespace Solvent

variable [BookLaw] [Price.InitialAPI]
variable {κ : Type} {M : Lab κ} {W : I → Venue M}
    {y : ∀ i, (W i).C.Obj → ℂ}

lemma slab_bill (hx : Solvent U V x) (hy : Solvent U W y)
    {A : Venue L} {B : Venue M}
    {E : A.C ⟶ B.C} {F : A.C ⟶ (mix U V).C} {G : B.C ⟶ (mix U W).C}
    {g : ∀ i, (V i).C ⟶ (W i).C}
    (s : Slab U V W E F G g)
    (h : ∀ᶠ i in U.f, (g i).pull (y i) = x i) :
    E.pull (bill U W G y) = bill U V F x := by
  unfold bill
  rw [← hy.charge.pull_comp, s.eq, hy.charge.pull_comp]
  apply congrArg
  rw [← DG.DMap.collect_one]
  apply s.cheap.via.collect hx.valid hy.valid hx.summable hy.summable tendsto_id
    one_ne_zero tendsto_const_nhds
  filter_upwards [h] with i hi using hi.trans (one_smul ℝ _).symm

end Solvent
end OAI.NumberTheory.Langlands.LatticeModifications.Lab.Venue
