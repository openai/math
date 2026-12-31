module

public import OAI.NumberTheory.Langlands.LatticeModifications.Matched
public import OAI.NumberTheory.Langlands.LatticeModifications.Station.Gales

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications

lemma Station.votes_tolls {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape} {I : Type*}
    (r : Station I l y) (A : Badges) (P : Reserve) :
    r.votes A P = fun k : A.slots => r.s0.tolls r.x P A k := by
  ext k s j
  rw [Schedule.tolls, show (fun j => r.s0.dab r.x P (A.atSlot k) (s,j)) =
    ∑ g ∈ A.filter (fun g => g.slot = k.val ∧ r.s0.side g.col = s),
      ((r.x g).width * (P g).width) • S.clock.len (r.s0.color g.col) from ?_]
  · simp [votes, map_sum, ← Finset.sum_filter, ClockData.vote]
  · funext j
    simp only [Schedule.dab,Badges.atSlot,Badges.onSlots,Finset.sum_filter,Finset.sum_apply,
      Finset.mem_singleton]
    refine Finset.sum_congr rfl fun g _ => ?_
    by_cases h : r.s0.side g.col = s
    · by_cases e : g.slot = k.val <;> simp [e,h,ClockData.ink,ClockData.stain_apply]
    · by_cases e : g.slot = k.val <;> simp [e,h,Ne.symm h,ClockData.ink,ClockData.stain_apply]

end OAI.NumberTheory.Langlands.LatticeModifications

