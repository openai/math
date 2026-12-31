module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.AdjoinOps
import OAI.NumberTheory.Langlands.IndepPair.TensorPolarization

/-!
# Pairing with fresh statics
-/

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Screen

variable {S : Static} {A B : Alphabet}
variable (X : Screen S) (F G : X.Flag A) (D E : S.Flag B)

theorem pair_adjoin :
    (X.adjoin F D).pair (X.adjoin G E) =
      F.pair G + X.rank * D.pair E + F.mean * E.mean + G.mean * D.mean := by
  simpa only [Rack.rk_top, Static.rank_eq, one_mul] using!
    (X.registers (Port.apart A B)).pair_tensor F.l2 D.l2 G.l2 E.l2

theorem mean_adjoin :
    (X.adjoin F D).mean = F.mean + X.rank * D.mean := by
  simpa only [Rack.rk_top, Static.rank_eq, one_mul] using!
    (X.registers (Port.apart A B)).mean_tensor F.l2.l1 D.l2.l1

end OAI.NumberTheory.Langlands.GaloisReciprocity.Screen
