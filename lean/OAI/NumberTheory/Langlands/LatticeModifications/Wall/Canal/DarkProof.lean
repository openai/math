module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal.Dark
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Eon.Valid.Echo
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Lamp.Hand

/-!
# Palette injectivity for unmarked points.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal

open _root_.CategoryTheory AG Space
theorem darkAPI (R : Roster) [ReelBase R] [Subsingleton R.I]
    [MarkerAPI R.p R.k R.n R.E] [PointMarkerAPI R.p R.k R.n R.E] :
    DarkAPI R := by
  constructor
  intro S q a h i α K _ _ _ _ u hu x y e f
  refine Lamp.hand_ext (ReelBase.branch h i).finiteMap (e.trans f.symm) (fun z _ => ?_)
  have no : (S.forget le_top).app u.x ≠ (h.project i).app z := by
    intro g
    obtain ⟨_,_,l⟩ := Eon.Valid.lamp_name u.x z g
    exact hu ⟨_,l⟩
  exact iff_of_false (fun t => no (e.symm.trans t.over)) (fun t => no (f.symm.trans t.over))

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Canal
