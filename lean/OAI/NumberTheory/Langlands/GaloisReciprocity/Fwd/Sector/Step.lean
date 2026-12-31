module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pipeline
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Blueshift
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Amplify
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Reconstruction
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.TrialsClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.DeltaClosure
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Studied.Scenes
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Marker
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Choice
import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector.Grading
public import OAI.NumberTheory.Langlands.RibbonAPI
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Passive
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.Good.SpecUnique

/-!
# Sector synthesis modulo upstream theorems

All stages (including Grade, Select and reconstruction).
To close the upstream inputs see `SectorClosure`.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector

open ArithmeticIntersections Arith

-- Amplification (via ribbon and passive ports)
private theorem amplify [Stock] [Ribbon.API] [WindowUp] :
    HaveAmplification := by
  intro A _ L U d T σ hd v w m p
  obtain ⟨_,ec⟩ := A.exists_ec
  obtain ⟨_,i⟩ := ec.ribbon
  obtain ⟨D,n,rfl⟩ := i.exists_rank hd
  have h := Stock.places A U
  refine ⟨fun i => (T i).passive D,
    ⟨fun i => (v i).passive h n hd,w,m,?_⟩, fun i => ?_⟩
  · intro a b lt
    obtain ⟨_,g⟩ := p lt
    exact ⟨_,g.passive D⟩
  · refine ⟨fun k => (v i).law_lensPair_passive h hd k,
      fun _ _ k => k.up n,?_⟩
    intro B _ s _ _ _ k
    exact k.passive n

private theorem setup [Stock] : Setup := by
  intro B _ s hs sp input
  obtain ⟨L,q,T,σ,t,v,c,u,a⟩ := input
  have := Stock.excess B
  have : ∀ p, (B.P.spec p).Good := fun p => (Stock.places B univ).spec (mem_univ p)
  have hp := Stock.places B s.good
  have hz := horizon hs
  have th := v.theory hz hp
  obtain ⟨b,hb⟩ := exists_box (t.valid 0).bw (half_pos (t.valid 0).width_pos)
  let d : Display B.P s L :=
    ⟨T,q,σ,t,c,a,u,th,fun n => (t.valid n).informed v hz hp th
      (fun hm => ((c n).cheap v).afford hm), hs, b,
        hb.trans_lt (half_lt_self (t.valid 0).width_pos)⟩
  obtain ⟨w,glass,g⟩ := d.studies
  exact ⟨_,_,_,_,w,g.scenes hs sp d.fit,glass⟩


-- Uniqueness of specialization (upstream)
private theorem discountAPI [Stock] : HasDiscount := by
  apply hasDiscount
  exact fun _ _ hs ht => hs.unique ht

public theorem slotResult [Stock] [Base.HaveRelay] [Base.HaveScaled]
    [LimitSpecAPI] [GoodModelAPI] [Ribbon.API] [WindowUp] : SlotResult := by
  have := hasPortal
  have := discountAPI
  have := can_print
  have res := @assemble (@setup _) (@rebase _ _ _ _)
    (@grade _ (@amplify _ _ _)) (@select _ _) (@reconstruction _)
  intro B _ _ _ s v f h
  exact res v f (trials_result (Stock.places B _) v h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Sector
