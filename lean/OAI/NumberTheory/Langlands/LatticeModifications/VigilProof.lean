module

public import OAI.NumberTheory.Langlands.LatticeModifications.VigilAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Years.FlockRipens
public import OAI.NumberTheory.Langlands.LatticeModifications.Scene.Ripen
public import OAI.NumberTheory.Langlands.LatticeModifications.Teller.DepositAPI
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Handshake.Ready

/-! # Closing the Vigil estimates -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT Teller Emission Supply Wall

variable [Serre.Available.{0}]
    {I : Type} {K : Ac.{0}} [Tensor K] {T : Theme I}
    {R : Roster} {S : Wall.Shape R} {F : Face} {Q : Counter S F}
    {x : Years K T} {U : UFrame I} {m : T.Records}

set_option backward.isDefEq.lazyProjDelta false

private theorem fits_flush [AngleLaw] [DepositLaw] [ReliefAPI] [Test.PushLaw]
    {p : x.Wide} {D : Deposit (m.station U F) (x.wide p m) Q}
    {b j} (h : D.Fits b j) (c) :
    D.passbook.Flush c (F.light j) := by
  refine ⟨h.sends.valid c,h.sends.sold c,?_⟩
  have o := h.served.on_
  rw [h.sends.passbook]
  intro X
  have z := (o.bond.handshake o.polished.rich).flat
    D.berth.mint.metal.price h.sends.feasible 1 X
  rw [one_smul] at z
  exact z

omit [Serre.Available] in
open Lab in
theorem VigilAPI.proved [AngleLaw] [DepositLaw] [ReliefAPI] [Test.PushLaw]
    [Counter.PayAPI] [BookLaw] [Price.InitialAPI] [SealLaw] :
    VigilAPI where
  flush h := fits_flush h
  rebate ci v a h f := by
    have ripe := f.ripens v
    obtain ⟨n,_,_,s⟩ := f
    apply h.rebate (Tdim := n) a ⟨inferInstance,ci,?_⟩ ripe
    refine s.mono ?_
    rintro i ⟨_,_,l,e⟩
    obtain ⟨_,_,g,rfl⟩ := l.fits
    rw [e]
    exact (g.sends.valid (by assumption)).valid

end OAI.NumberTheory.Langlands.LatticeModifications
