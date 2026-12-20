module

public import OAI.NumberTheory.ShaAV.NN.Theory
public import OAI.NumberTheory.ShaAV.Disc.Basic
public import OAI.NumberTheory.ShaAV.Metric.API

/-! ## Good places for packet arguments -/

@[expose] public section
noncomputable section

namespace SAV.Mark

open OAI.NumberTheory.ShaFiniteness OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter

variable [NNData]

structure Good (X : AV) {p : Nat.Primes} (e : Pad p) : Prop where
  disc : X.param.Disc (.fin e) 1
  slack : X.slack (.fin e) = 1
  jet : X.GoodJet p

lemma eventually_good [DiscKit] [NNTheory] (X : AV) [X.Algebraic] :
    ∀ᶠ p in cofinite, ∀ e : Pad p, Good X e := by
  obtain ⟨K,_,hK⟩ := AV.Algebraic.exists_defined (X := X)
  have hp := X.param_defined (hK.mono (le_alg K))
  filter_upwards [X.param.discSlack.cofinite, X.slack.cofinite, X.eventually_goodJet]
    with p hd hs hj e
  exact ⟨by simpa only [hd e, inv_one] using DiscKit.global_disc hp (.fin e), hs e, hj⟩

end SAV.Mark
