module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Encore
public import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Opera.Ushers
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Applause
import OAI.NumberTheory.Langlands.LatticeModifications.Tiny.Queue

/-!
# Bookkeeper
-/

namespace OAI.NumberTheory.Langlands.LatticeModifications.Tiny

open Supply PIT Peak Wall Rees Filter Topology DG

set_option autoImplicit false

public theorem theorem_of
    [RoofLaw] [MintLaw] [Probe.ComparisonAPI] [Probe.FundingAPI] [Test.PushLaw]
    (front : FrontRow) : Kit where
  cash := by
    intro _ _ _ _ x y v _ _ U D P p w q z sat inp X
      h space awards pos fuel guarantee ready sib cc credit sunrise
    obtain ⟨L,top,lift,pay⟩ := fuel
    let o : Opera x y v U w :=
      ⟨D,P,p,z,rate q,sat,L,h,space,awards,ready,sib,cc,credit,top,pay⟩
    have e := o.ushers
    obtain ⟨c,tune⟩ := stage o e
    refine Tuned.cash front e tune guarantee rfl ?_ sunrise
    filter_upwards [lift,self_mem_nhdsWithin] with a burst ha
    exact o.admit a ha (mul_pos pos (pow_pos (Rat.cast_pos.mpr ha) _)) burst

end OAI.NumberTheory.Langlands.LatticeModifications.Tiny
