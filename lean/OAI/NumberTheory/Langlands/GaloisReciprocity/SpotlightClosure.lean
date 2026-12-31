module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.SpotlightDefs
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.PhysicalVenue
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Annuli.AnnuliAPI
public import OAI.NumberTheory.Langlands.Stabilizers
public import OAI.NumberTheory.Langlands.Roll.Records
import OAI.NumberTheory.Langlands.BlochKato.Theater.ProjectClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Planner
import OAI.NumberTheory.Langlands.GaloisReciprocity.EmitterClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Pressure.LocalClosure

public section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open BlochKato

open Annuli FundamentalCurve

theorem spotlight [Pricer] (h : ∀ p [Fact (Nat.Prime p)], Guarantees p Venue.Physical)
    [HaveStabilizers] {B : Base} [B.Valid] (T : Tower B) [T.Valid]
    (O : Origins T.K) (S : Roll T.K) (hS : S.Ready) : Spotlight O S := by
  apply Theater.withProject
  intro _ _ _ project C real D qual
  have := emitter
  have := Pressure.pressure_theorem h
  refine Exists.imp (fun _ ⟨g,_,p⟩ => ⟨g,p⟩)
    (project real hS qual zero_lt_one (fun _ => Paid D) ?_)
  intro _ _ _ _ _ _ _ _ _ _ _ hs hd hg hm hj rate _ _ hw _ _ stoked _ hk d scale
  exact planner hs hd hg hm hj qual hw hk stoked rate d scale

end OAI.NumberTheory.Langlands.GaloisReciprocity
