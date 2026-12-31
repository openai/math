module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TellerRetake

/-!
# Sharing cuts exactly under an incline
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT
open Filter LatticeModifications
open scoped Ac

open Supply
namespace Reprint

variable {I : Type} {M : Machine I} {R : M.Revision} {i : I} {B : Tokens}
variable {p : Lamps M} (P : Plate p) (P' : Plate (M := M.revise R) p)

lemma repayment (h : Reprint M R i B)
    (eqs : ∀ X, X ⊆ B → X.Plain → P.cut i X ≍ P'.cut i X)
    {a : Pkt (M.N i) Grade} (u : a.Housed B) {r : a.idx → Slip M i}
    (v : ∀ j, (r j).Valid (word (a.term j))) :
    P.packet i a r ≍ P'.packet i a (fun j => (r j).revise R) := by
  refine HEq.trans (heq_of_eq ?_) (h.packet P' u v)
  unfold Plate.packet
  congr 1
  ext1 j
  have e := (v j).principal
  have sub := e.subset.trans (housed_word (u j))
  have same := eq_of_heq ((eqs _ sub e.plain).trans (h.cut P' sub).symm)
  unfold Plate.atom Plate.signed
  rw [same]

end Reprint
end OAI.NumberTheory.Langlands.LatticeModifications.PIT
