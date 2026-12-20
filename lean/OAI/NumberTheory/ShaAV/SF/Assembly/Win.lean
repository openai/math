module

public import OAI.NumberTheory.ShaAV.SF.Assembly.CashOut

/- Modified from ShaFiniteness.Assembly.Win; see also credits in ShaFiniteness. -/

/-!
# Putting the simultaneous choices together

One width d serves the *whole finite request* by taking d small enough.
For each good requested leaf, activate its scene by the tensor assumption
and the bill bound. Use that activation at width d to win that leaf at every
projection (other than the single excluded prime).

-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

namespace Assembly
open OAI.NumberTheory.RankCircuits EC OAI.NumberTheory.HeckeWeil.AR Activation Terminal
open Filter Topology

private lemma narrowV (s : Finset ℚ) :
    ∃ d, 0 < d ∧ ∀ t ∈ s, d ≤ scale t / 10 :=
  Eventually.exists (f := 𝓝[>] (0 : ℝ))
    (Eventually.and self_mem_nhdsWithin ((eventually_all_finset s).mpr fun t _ =>
      eventually_nhdsWithin_of_eventually_nhds (ge_mem_nhds (by money))))

variable [TapeTheory] [FlagTheory.{1}] [PriceTheory] [CrossTheory] [ActivationTheoryV]

instance : AccessV where
  activate a kit := by
    obtain ⟨ac,h⟩ := ActivationTheoryV.activate a kit
    refine ⟨ac,fun S menu T _ prep => ExperimentV.ready prep ?_⟩
    intro n k x req
    obtain ⟨d,hd,thin⟩ := narrowV req
    refine ⟨x.family S hd, ?_⟩
    intro t ht low
    let y : LeafV a n k := {x with S,menu,T,time := t}
    rw [bill_hereV] at low
    have act := h y.scene T low
    filter_upwards [eventually_cofinite_ne a.arena.p] with q hq
    exact y.won hd (thin t ht) act hq

end Assembly
end OAI.NumberTheory.ShaFiniteness
