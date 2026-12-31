module

public import OAI.NumberTheory.Langlands.LocalWeil.Class
public import OAI.GroupTheory.Langlands.TopAb

/-!
# Local Artin map (arithmetic)

Data definition. See `LocalReciprocity.Reciprocity`.
-/

public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open GroupTheory.Langlands

open LocalWeil Topology

variable (K : Type) [NontriviallyNormedField K] [LocalFld K]

open Classical in
/-- Local reciprocity map in arithmetic convention (uniformizer maps to
arithmetic Frobenius on the residue field). -/
def artLocal : Kˣ →ₜ* TopAb (AbsGal K) :=
  if h : IsTopAb (classArith K) then
    h.lift ((TopAb.mk _).comp (toGalois K))
  else 1

theorem artLocal_classArith_of_isTopAb (h : IsTopAb (classArith K)) (w : LocalWeil K) :
    artLocal K (classArith K w) = TopAb.mk _ (toGalois K w) := by
  rw [artLocal, dite_eq_left h, h.lift_apply]
  rfl

end OAI.NumberTheory.Langlands
