module

public import OAI.NumberTheory.Langlands.LatticeModifications.RatesRoll
public import OAI.NumberTheory.Langlands.LatticeModifications.StationValid

/-!
# Rolling a word at a station
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Station

open Filter Rates

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F} {p : Nat.Primes}
  {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*} {U : UFrame I}

abbrev roll (r : Station I l y) (A : Badges) (P : Reserve) (i : I) : Roll :=
  ⟨A,r.x,r.micro i,(r.s i).score,P⟩

lemma Valid.fastJobs {r : Station I l y} {A} (hr : r.Valid U A)
    (h : Chassis S.clock) (P : I → Reserve) :
    FastJobs U (fun i => (r.roll A (P i) i).job h) := by
  refine fast_roll h U A r.x r.micro (fun i => (r.s i).score) P hr.flight.big fun b hb => ?_
  obtain ⟨c,hc⟩ := exists_gt |r.s0.score b|
  filter_upwards [(hr.s.score b hb).abs.eventually (gt_mem_nhds hc),
    (hr.flight.big b hb).lg.eventually (eventually_ge_atTop c)] with i hi hi'
  exact (le_of_lt hi).trans hi'

end OAI.NumberTheory.Langlands.LatticeModifications.Station
