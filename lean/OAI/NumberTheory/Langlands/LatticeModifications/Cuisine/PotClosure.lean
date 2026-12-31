module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Pot
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Peal
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Bounty
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Terminus.Closure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Tide.CoastClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Ridge.Rain
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Forge.EarlyBird
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseKey
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseSea
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.CloseStone
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Upper.Close
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.WindingsClosure
import OAI.NumberTheory.Langlands.LatticeModifications.XP.ServiceClosure

/-!
# Paid renewal closure
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine

theorem pot [Serre.Available.{0}] : Pot := by
  let := PIT.openWater
  let := PIT.harborCore
  let := PIT.bareHand
  let := PIT.Forge.burstLaw
  let := PIT.crosswind
  let := PIT.haulReady
  let := PIT.keystoneLaw
  let := PIT.Upper.close
  let := XP.haveService
  let := Tide.coast
  constructor
  intro K _ I T x U buttons s m Z _ r u wide F G p q τ k ready av live switch funds
  have ad := Terminus.adapted_avenue ready.good av
  have brass : PaidPlan.Brass buttons s m u.face wide r p q τ k := by
    have ad' := Terminus.adapted_avenue ready.good av.symm
    obtain ⟨seats,uniform,even⟩ :=
      Terminus.seats Terminus.whistleClosure ready av live switch (u := τ) funds
    have L := ad.primed ready
    have R := ad'.primed ready
    rw [av.fx] at L
    rw [av.symm.fx] at R
    exact ⟨⟨av,L,R,ready.xy,Terminus.solo_slot ready⟩,
      toss_pair ready.xy switch,funds,seats,uniform,even,ad.split ready,
      fun aim => Terminus.flavor Terminus.whistleClosure ready av funds _ _ aim⟩
  apply brass.plan
  intro t n y g pitch R many A sp
  obtain ⟨_,_,h,f,e⟩ := (Ridge.rain funds).simple y g pitch R many A sp
  refine ⟨_,_,h,f,?_⟩
  filter_upwards [e.before,n.allowed.valid,n.mark] with i h v m
  exact h (t.mark i) v (m.2 funds.choose_spec.age.nonempty)

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
