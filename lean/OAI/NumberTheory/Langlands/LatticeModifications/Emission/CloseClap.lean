module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Clap
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.CloseRecord
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Lot.Footage.ThreadReel
import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.Revoice

/-! Clip closure via wide rewiring -/

public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission

open Filter

theorem clapLaw : ClapLaw := by
  constructor
  intro _ K _ I L S U W H Z x π F m p s h
  refine ⟨((haveRecordLaw K .direct).recorded h).valid,fun c => ?_⟩
  let z := x.rewire x.wiresPi
  have t : z.Choir π p s F m := h.rewire _
  have w : ∀ᶠ i in U.f, (z i).Wide := .of_forall x.rewire_wide
  let u := z.footage π F m
  let e := F.plainHead.eff
  refine ⟨_,u.toClip e,?_⟩
  refine Eq.mpr (congrArg ((z.scene U F m).Dense c) (u.clip (e := e))) ?_
  exact (haveRecordLaw _ c).joint t w

end OAI.NumberTheory.Langlands.LatticeModifications.Emission
