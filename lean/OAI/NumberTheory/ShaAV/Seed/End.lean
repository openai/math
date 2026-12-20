module

public import OAI.NumberTheory.ShaAV.Seed.Pay
public import OAI.NumberTheory.ShaAV.Seed.Extract
public import OAI.NumberTheory.ShaAV.Seed.Prelim
public import OAI.NumberTheory.ShaAV.Seed.SpanAPI

/-!
# End of point construction

Apply the high-period small-section spanning lemma for switches.
Both requests now follow from the origin, division and marked-root stages.
-/

@[expose] public section
noncomputable section

namespace SAV.Approx

open Filter OAI.NumberTheory.RankCircuits OAI.NumberTheory.ShaFiniteness

variable [NNData] [Span.API] [MetricKit]
variable {X : AV} [X.Algebraic] [X.Standard] [X.Simple] {F : Amb} [NumberField F]

theorem make (hg : 0 < X.g) (d : X.Defined F) (S : Finset Nat.Primes) (hs : Safe X S) :
    ∀ᶠ u in largeV X.g, Origins d S u → (∀ p ∉ S, CanDivide d S u p) → Roots d S u →
      ∀ p M (T : Twist (X.auto d)), Input S u p M T → Output S u p T := by
  obtain ⟨A, -, plain⟩ := Span.PlainAPI.plain X
  obtain ⟨c, -, switches⟩ := Span.API.for_switch X hg F d
  filter_upwards [ParamV.eventually_dim, eventual_nat X.g X.e,
    eventual_real X.g A, eventual_nat X.g c] with u hd he ha hc
  intro origins div roots p M T h
  obtain ⟨K, nK, a, z⟩ := origins p M T h
  obtain ⟨good, unit⟩ := hs p h.clean
  refine z.output roots (div p h.clean) hd h.low h.high good (unit u) ?_ ?_
  · exact span_paid _ (plain K (d.mono z.le) _).symm.le ha he h.high (Nat.sub_le ..)
  · intro τ ht
    have sp := switches T z.le z.defined z.alg (z.height.trans (by money only))
      (z.grid _ ht) u.D_pos ht (start_cost z.budget) (hc.trans (p_large h.low))
      (ordSw_pos u) (hc.trans (by money only)) (by rw [← hd]; exact cost_bound h.high)
      (h.high.trans (by money only)) (p.prop.one_le.trans h.ple) h.killed (h.for_span hc)
    refine sp.symm.le.trans (Submodule.span_mono ?_)
    intro f hf
    exact ⟨hf.1.mono (by money only [hc]), fun e i => hf.2 e _ (mem_pair.mp i.property)⟩

end SAV.Approx
