module

public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.Escort
public import OAI.NumberTheory.Langlands.LatticeModifications.Deposit

/-!
# Unary callers

For a Unary Mandate appointment the caller is given by a Teller,
i.e. by the schedule and ray predicates of a deposit. This allows
the unary syntax and call proofs to be stated directly in terms
of deposit fields; we need no larger agenda here.

For a winning play of sufficient dimension and at a live fee, the
caller schedule requires only plain usage. Thus
its admits include those of the (more restrictive) teller schedule.
Similarly the caller noon condition asks for shifts at all positive
rational multiples, large ones killing; use the teller shifts
(and for zero scalar, use the canonical large multiplier).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit

open PIT Supply Wall Peak

variable {I : Type} {M : Machine I} {R : Roster} {S : Wall.Shape R}
  (w : Wharf M) {v : Viewer M} {Q : Counter S w.st.F}
  (D : Deposit w.st v Q) (h : w.st.F → ℚ)

@[instance_reducible]
def pod : Pod S M where
  wharf := w
  P := Q
  H := h
  orders := (D.edict w).toOrders

@[instance_reducible]
def caller : Caller (D.pod w h) v.lamp where
  dim := D.orchard.dim
  win x a := D.award.wins x a
  fee := D.office.duo
  rays := D.teller.emits

lemma calls : (D.caller w h).Calls v.mask where
  shot := (D.teller.shot_iff w Q D.office ..).mp
  apart := (D.teller.apart_iff w.st Q D.office _).mp
  motion {n φ q} m := by
    rcases (D.teller.motion_iff w Q D.office φ q).mp m with g | g | g
    · exact Or.inl g
    · right; left
      obtain ⟨r, ⟨Y, a, b, f, performs, k, -, l, stack, acts⟩, eq⟩ := g
      refine ⟨r, ⟨Y, a, b, f, performs, k, l, ?_, acts⟩, eq⟩
      intro j
      refine (stack j).steps.mono fun i steps t ht F g => ?_
      obtain ⟨_, k⟩ := steps t ht
      cases k.symm.trans g
    · exact Or.inr (Or.inr g)

open scoped NNRat

lemma noon (p : D.Posted) : (D.caller w h).Noon where
  unique := emits_unique
  eff g := by
    rcases g with ⟨r, -, -, rfl, -⟩
    exact (r • Q.costs.scalar).property
  full := by
    refine ⟨D.large, ?_⟩
    intro t ht
    let r : ℚ≥0 := ⟨t, ht.le⟩
    have hr : 0 < r := ht
    change ∃ f k, D.teller.emits (r • Q.costs.scalar).val f k ∧ _
    by_cases e : (D.large : ℚ) ≤ t
    · have u : D.large ≤ r := by exact_mod_cast e
      by_cases z : Q.costs.scalar.val = 0
      · obtain ⟨f, k⟩ := p.kill true
        exact ⟨f, true, by simpa [z] using k, fun _ => rfl⟩
      refine ⟨_, true, ⟨r, hr, fun h => (z h).elim, rfl, rfl, fun _ => ?_⟩, fun _ => rfl⟩
      exact p.large_enough.le.trans (mul_le_mul_of_nonneg_right
        (by exact_mod_cast u) p.tiler.pos.le)
    · obtain ⟨f, k⟩ := p.emits r hr
      exact ⟨f, false, k, fun h => (e h).elim⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Teller.Deposit
