module

public import OAI.NumberTheory.Langlands.RawPP.Length.LengthVal
import OAI.NumberTheory.Langlands.PP.CutsBasic

public section

namespace OAI.NumberTheory.Langlands.RawPP.Length

variable {C : Ac} {S : PP C} {G : Type} [AddCommGroup G] {X Y : C}

/-- An exchange formula for additive lengths combining modularity and
kernel/range additivity. -/
theorem exchange (L : S.Length G) (f : Mor X Y) (p : S.pred X) (q : S.pred Y) :
    L (p ⊓ S.pre f q) + L (S.map f p ⊔ q) = L p + L q := by
  rw [L.add f _, S.map_inf_pre, inf_assoc,
    inf_eq_right.mpr (S.pre_mono f (bot_le (a := q))), L.add f p]
  rw [add_assoc, add_comm (L (S.map f p ⊓ q)), L.sup_add_inf, add_assoc]

end OAI.NumberTheory.Langlands.RawPP.Length
