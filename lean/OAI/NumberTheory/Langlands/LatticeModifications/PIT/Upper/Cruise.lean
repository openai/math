module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Ration
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Share

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper

open _root_.CategoryTheory Limits DG Supply Cube

variable {I D ι : Type} {M : Machine I} [AddCommGroup D]
variable {e : Edict M D ι}


variable [RoofLaw] {a : Crew M D} (w : a.Sound e True) (o : Reserves e)
  {r : Reader M D} {h : Heading D ι}

include w o

theorem valid_sailing {x : Context M D} (v : r.Sailing e h x.stamp) (g : x.Global e) :
    (Reader.page (v.global g)).Valid :=
  let ⟨_,k,u⟩ := audited_sailing w.basic v
  u.full_valid (share w o k ⟨_,_,u.toRoute⟩) g _

theorem cruise {t} (v : r.Sailing e h t) : r.Cruise e h t := by
  rintro l k x rfl g live
  exact exact_of_null (v.global g) (valid_sailing w o v g)
    (launch_runs w.basic k) live (launch_null w.basic k (invited w.basic k))

end OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper
