module

public import OAI.NumberTheory.ShaAV.Taylor.Frame
import OAI.NumberTheory.ShaAV.Analytic.Cauchy
import OAI.NumberTheory.ShaAV.Disc.Add

/-!
# Good worlds for packet interpolation
-/

public section
namespace SAV.Packet

open Filter OAI.NumberTheory.RankCircuits.EC

variable [NNData] (X : AV) [X.Standard] [X.Algebraic]

theorem good_of_disc {q : Nat.Primes} {e : OAI.NumberTheory.ShaFiniteness.Pad q}
    (hs : X.slack (.fin e) = 1) (hd : X.param.Disc (.fin e) 1) (hg : X.GoodJet q) :
    Good X e where
  slack := hs
  jet := hg
  integ a j d := by
    simpa only [one_pow, mul_one, World.loss_ultra, Frame.arc] using
      (hd.add_gauss a.peak j).coeff_uniform zero_lt_one d

theorem eventually_good [NNTheory] [DiscKit] :
    ∀ᶠ q : Nat.Primes in cofinite, ∀ e : OAI.NumberTheory.ShaFiniteness.Pad q, Good X e := by
  obtain ⟨F, _, hF⟩ := AV.Algebraic.exists_defined (X := X)
  have hp := NNTheory.param_defined X (hF.mono (OAI.NumberTheory.ShaFiniteness.le_alg F))
  filter_upwards [X.slack.cofinite, X.param.discSlack.cofinite, NNTheory.eventually_goodJet X]
    with q hs hd hg e
  have h := DiscKit.global_disc hp (.fin e)
  rw [hd e, inv_one] at h
  exact good_of_disc X (hs e) h hg

end SAV.Packet
