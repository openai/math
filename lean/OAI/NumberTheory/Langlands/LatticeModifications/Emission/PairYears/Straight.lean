module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Shift.Connect
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Aligned

/-!
# Changing costumes on both lanes
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

namespace Emission.PairYears

open Supply
variable {K : Ac.{0}} [Tensor K] {I J : Type} {U : UFrame I} {V : UFrame J}
variable {S : Theme I} {T : Theme J}

abbrev dress (P : PairYears K S) (a : P.yr.Layouts) : PairYears K S :=
  ⟨P.yr.resize a, P.lamp⟩

variable [Serre.Available.{0}]
variable {P : PairYears K S} {Q : PairYears K T} {b : U.Branch V}

lemma Aligned.dress {k : Shift P.yr b Q.yr} {l : Shift P.wide b Q.wide}
    (h : P.Aligned Q k l) (a : P.yr.Layouts) (c : Q.yr.Layouts) :
    (P.dress a).Aligned (Q.dress c) (k.resize a c) (l.resize a c) where
  links {m n} t :=
    have t' := h.links (m := m) (n := n) ⟨t.tray, t.reel⟩
    ⟨t'.tray, t'.reel⟩
  downs := h.downs

end Emission.PairYears

end OAI.NumberTheory.Langlands.LatticeModifications
