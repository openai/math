module

public import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Peak
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Turntable
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon.Select
import OAI.NumberTheory.Langlands.IdealClosure
import OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.RowClosure

/-!
# Focus
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon

public theorem focus : Focus := by
  intro G _ _ _ _ _ _ S d H P
  obtain ⟨M⟩ := P.gear
  obtain ⟨c,A,a,hc,m,n⟩ := select P M
  let J := wheel M a
  have ang : Angular J := angular_wheel M hc a
  have nz : cogWheel J ≠ 0 := cogWheel_ne ang n
  have : Nontrivial (cog J) := cog_nontrivial n
  obtain ⟨e,rate⟩ := pitch_rates nz
  let B : Factor := {
    A := A.A
    V := cog J
    j := cogWheel J
    ne_zero := nz
    angular := angular_cog ang
    d := e
    nonneg := rate.nonneg
    scale := rate.scale }
  refine ⟨B,A.a,A.inj,m,?_,?_⟩
  · intro g hg x
    obtain ⟨u,r⟩ := A.normal g hg
    exact ⟨u x,r x⟩
  · intro f hf y
    have := rowPW A.A
    obtain ⟨spec,sq⟩ := spectrum_transfer A.a hf.toSpectrum P.nonneg rate
      (fun _ _ ht => carries P hc a m (hf.safe ht)) y
    exact ⟨spec,fun X t => sq X t⟩

end OAI.NumberTheory.Langlands.FundamentalCurve.LocalLaw.Horizon
