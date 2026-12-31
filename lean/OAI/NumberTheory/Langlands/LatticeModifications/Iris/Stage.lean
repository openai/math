module

public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.House
public import OAI.NumberTheory.Langlands.LatticeModifications.Iris.Current
import OAI.NumberTheory.Langlands.LatticeModifications.Iris.StoryProof

/-!
# Visibility stages
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Iris

open PIT Ministry Worth Custodian Supply Filter

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {s : Spire l} {Ω : Mask S} {e : Eagle s Ω}
variable {I : Type} {M : Machine I} {L : Lamps M} {h : Holders L} {r : PIT.Station I}
  {Q : Floor r h e}

abbrev table (Q : Floor r h e) : Atlas r h :=
  ⟨Q.D,Q.c,Q.b,Q.W⟩

abbrev stage (Q : Floor r h e) (allows : Province l → Prop) : House (table Q) e :=
  ⟨Q.raw false,Q.raw true,Q.Z,Salty s e.P allows⟩

namespace Current

variable {allows : Province l → Prop} (k : Current Q allows)
include k

lemma standing : (stage Q allows).Standing where
  eagle := k.paid.eagle
  valid := ⟨k.instruments,k.paid.printing,k.gates.slotted.pad,k.gates.slack.trim⟩
  split :=
    let p := k.bonus.print false
    ⟨p.slots,p.west,p.east,p.joint,p.square⟩
  story := StoryTools.story k.paid.eagle k.cone k.detector k.honest fun _ => id
  safe _ v := ⟨e.P,k.allowed,grows_refl _ _,_,v,rfl⟩

end Current
end OAI.NumberTheory.Langlands.LatticeModifications.Iris
