module
public import OAI.NumberTheory.ShaFiniteness.Initial.Theory
public import OAI.NumberTheory.ShaFiniteness.Initial.Creation
public import OAI.NumberTheory.ShaFiniteness.Initial.Wrap
public import OAI.NumberTheory.ShaFiniteness.Initial.Build
public import OAI.NumberTheory.ShaFiniteness.Initial.Open
public import OAI.NumberTheory.ShaFiniteness.Initial.Meter.Listen

/-!
# Initial model: assembly
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Init

open OAI.NumberTheory.RankCircuits
set_option synthInstance.maxSize 4096

theorem premiere [TapeTheory] [FlagTheory.{1}]
    [RCPortalTheory] [WearTheory] [ShowTheory] [PodTheory.{1}]
    (q : Plans) : InitialTheory := by
  obtain ⟨κ,big,produce⟩ := q
  refine ⟨Cutting.budget κ,Cutting.one_le_budget big,?_⟩
  intro D hd room
  obtain ⟨⟨p,h⟩,ok⟩ := PodTheory.exists_works.{1}
  obtain ⟨s,k,d,l⟩ := build big hd h
  obtain ⟨t,rfl,paid,⟨album⟩⟩ := produce s k p
  obtain ⟨w,rfl⟩ := t.world
  obtain ⟨u,rfl⟩ := w.cutting paid
  subst h D
  obtain ⟨M,e⟩ := u.model ok album
  refine ⟨M, ?_⟩
  rw [e, ← k]
  exact ⟨rfl,u.opens room⟩

end OAI.NumberTheory.ShaFiniteness.Init
