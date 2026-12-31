module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Pencil

/-! # Slot arrows -/

@[expose] public noncomputable section

open CategoryTheory
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape
open AG Space

variable {R : Roster} (S : Shape R)
  {l m s : ℕ∞}
  (i : R.I)
  {w : List (Step R.n R.E)}

def slotMapAs (hw : (S.profile i).word = w) (hs : S.throttle m = s) :
    (S.traffic m).Map
      (uAtlas.action R.p R.k R.σ (S.voyageRoom i hw hs)).gd (S.slotAs m i hw) := by
  subst w s
  exact S.slotMap m i

lemma slotMapAs_voyage (hw : (S.profile i).word = w) (hs : S.throttle m = s)
    (k : S.Fits m l) :
    (S.runMap k).arr ≫ (S.slotMapAs i hw hs).arr = (S.voyageMap k i hw hs).arr := by
  subst w s; rfl

namespace Rattle.Hot

variable {S} {r : S.Rattle} (z : r.Hot)

abbrev windowGD (m : ℕ∞) := (uAtlas.action R.p R.k R.σ (z.roomOld m)).gd

abbrev chuteMap (m : ℕ∞) : (S.traffic m).Map (z.windowGD m) (z.chute m) :=
  S.slotMapAs z.i ((r.tip z.i).src z.h) rfl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Shape.Rattle.Hot
