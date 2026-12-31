module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Plate

/-!
# A finite meet of operational plates
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Union

open PIT

set_option autoImplicit false

variable {I : Type} {M : Machine I} {p : Lamps M} {ι : Type*}

def meet (a : Finset ι) (f : ι → Plate p) : Plate p :=
  fun i A => a.inf (fun j => f j i A)

lemma meet_empty (f : ι → Plate p) : meet ∅ f = ⊤ := rfl

lemma meet_insert [DecidableEq ι] (j) (a : Finset ι) (f : ι → Plate p) :
    meet (insert j a) f = f j ⊓ meet a f := by
  funext i A
  rw [meet, Finset.inf_insert]
  rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Union
