module

public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Arena
public import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Discharge.Return
public import OAI.NumberTheory.Langlands.PNT.ThetaIntegral.ThetaIntegral
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Impossible
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Rectangle
import OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run.Settings
import OAI.Analysis.Langlands.Growth.Tactic

/-!
# Passive sensor obstruction
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run

open Analysis.Langlands

open GaloisReciprocity

open Real Filter

public theorem stop [PNT.ThetaIntegral] (api : Discharge.API) : Forbid := by
  obtain ⟨N,n,box⟩ := rectangle
  obtain ⟨D,d,cnt⟩ := count
  intro ι U T B δ ε C η huge bp e c eta ev
  have logb : ∀ᶠ i in U.f, log (T i) ≤ B i := ev.mono fun _ h => h.2.1
  have bh : Huge (U.cls B) := by growth [huge, logb]
  have ea : ∀ᶠ i in U.f, 10^100 ≤ B i := by growth [bh]
  have eb : ∀ᶠ i in U.f, (B i)^10000 ≤ T i := by growth [huge, bp, bh]
  have ec : ∀ᶠ i in U.f, C ≤ B i := by growth [bh]
  have en : ∀ᶠ i in U.f, N ≤ B i := by growth [bh]
  have ed : ∀ᶠ i in U.f, (T i)^(-η) ≤ 1/(B i)^100 := by growth [huge, bp, bh, eta]
  have elo : ∀ᶠ i in U.f, (T i)^20 ≤ exp (ε*T i) := by growth [huge, e]
  have ehi : ∀ᶠ i in U.f, D*exp (T i) / T i ≤ exp (T i)/√(T i) := by growth [huge, d]
  have et : ∀ᶠ i in U.f, 0 < T i := by growth [huge]
  suffices ∀ᶠ _ in U.f, False from this.exists.choose_spec
  filter_upwards [ev, ea, eb, ec, en, ed, elo, ehi, et] with i g a b cb nb sd lo hi t
  obtain ⟨⟨d0,d1⟩,-,K,fin,S,F,I,inst,P,q,E,τ,tau,on,ok⟩ := g
  let J : ℝ := Fintype.card I
  have bounds : Envelope (T i) (B i) C (δ i) N J :=
    ⟨a,b,c,cb,d0,d1.trans sd,n,nb,lo.trans ok.many,
     ((le_div_iff₀ t).mpr (cnt _ t.le I inst q ok.distinct ok.banded)).trans hi⟩
  have tune := bounds.tune ε τ tau
  let := Fintype.ofFinite K.G
  have ready : Ready (settings (T i) ε (B i) C (δ i) N J τ) E q :=
    ⟨tune,on,ok,rfl,box _ _ tune rfl⟩
  exact ready.impossible api

end OAI.NumberTheory.Langlands.WeightMonodromy.ASC.Run
