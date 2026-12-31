module

public import OAI.NumberTheory.Langlands.Law.Main
public import OAI.NumberTheory.Langlands.LawEnvelope
import OAI.NumberTheory.Langlands.Law.Joint
import OAI.CategoryTheory.Langlands.BoxAc.ModuleBox
import OAI.NumberTheory.Langlands.ActionA.CoherentOn
import OAI.CategoryTheory.Langlands.BoxAc.LawBox

/-! # Coupling via joining over a free module shape -/

public section

namespace OAI.NumberTheory.Langlands.Law

open CategoryTheory.Langlands.BoxAc ActionA

theorem proveCouple [EnvelopeAPI] : CoupleAPI where
  couples {A} _ _ _ _ join {B C D} _ _ _ _ {S T F G} s t h k eq := by
    let f := evalMod S F s
    let g := evalMod T G t
    have r := (observe_eq_iff f.toAF g.toAF).mp eq
    have hr : S.law.pull f.toAF = T.law.pull g.toAF := by
      rw [f.pull_law,g.pull_law]
      exact funext fun _ => r _
    obtain ⟨E,_,_,U,i,j,v,l,c,a,b,d⟩ := joint_iso join h k f g hr
    refine ⟨E,_,_,U,i,j,c s t,l,l.measured,a,b,⟨?_⟩⟩
    let P := (box C A).right (tUnit A)
    let e : AI (P.seq f.toAF) F := S.unitAI.pre F
    let e' : AI (P.seq g.toAF) G := T.unitAI.pre G
    exact (e.symm.post i.toAF).trans (((v.toAT.iso d).pre P).trans (e'.post j.toAF))

end OAI.NumberTheory.Langlands.Law

