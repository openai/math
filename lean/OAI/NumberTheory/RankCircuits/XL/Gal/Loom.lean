module

public import OAI.NumberTheory.RankCircuits.XL.Gal.Chart

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.Gal

open North

variable {p q : Nat.Primes} {a : Anchor p} {r : LRes p q}

/-- Local chamber charts, selectors and interface point away from p. -/
structure Gauge.Away (b : Gauge r) : Prop where
  /-- Unramified chamber. -/
  ur (h : r.Ur) : Nonempty (Chart b {V | V.Ur})
  /-- Special chamber with prescribed sign. -/
  st (h : r.Ur) {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) :
    Nonempty (Chart b {W | W.StSign s})
  /-- A selector forcing the special chamber, nonzero at a given strict point. -/
  st_select (h : r.Ur) {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) (hu : ¬ V.Ur) :
    ∃ f, b.Generates f ∧ f V ≠ 0 ∧ ∀ W, f W ≠ 0 → W.StSign s
  /-- Interface point in the intersection. -/
  interface (h : r.Ur) {s} {V : Lifting r} (hs : V.Solid) (hv : V.StSign s) :
    ∃ W : Lifting r, W.Solid ∧ W.StSign s ∧ W.Ur
  /-- Chamber with prescribed profile. -/
  profile (h : ¬ r.ScalarI) {V : Lifting r} (hv : V.Solid) :
    Nonempty (Chart b {W | W.profile = V.profile})
  profile_select {V : Lifting r} (hv : V.Solid) :
    ∃ f, b.Generates f ∧ ∀ W, f W ≠ 0 ↔ W.profile = V.profile

/-- Generation of all global traces by local slices and finitely many extra traces,
on packets unramified outside S∪Q. -/
def Anchor.Power {S : Finset Nat.Primes} (b : (q : S) → Gauge (a.bar.here q.val))
    (Q : Finset Nat.Primes) {e : ℕ} (gs : Fin e → GQ) : Prop :=
  ∀ ⦃ι : Type⦄ [Finite ι] (z : ι → Packet a), (∀ i, ∀ q ∉ S ∪ Q, (z i).Ur q) →
  ∀ R : Subalgebra ℤ_[p] (ι → QL p),
    (∀ q, EntriesIn R (fun i => (b q).slice ((z i).here q.val))) →
    (∀ j, (fun i => (z i).tr (gs j)) ∈ R) →
    ∀ g, (fun i => (z i).tr g) ∈ R

class Loom : Prop where
  trace_gen {p : Nat.Primes} {a : Anchor p} {ι : Type} [Finite ι] (z : ι → Packet a)
      {R : Subalgebra ℤ_[p] (ι → QL p)}
      (ht : ∀ g, (fun i => (z i).tr g) ∈ R) :
    EntriesIn R (fun i => (z i).toLifting)
  gauges {p q : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
      (r : LRes p q) :
    ∃ b : Gauge r, (q = p → Nonempty (Chart b Set.univ)) ∧ (q ≠ p → b.Away)
  auxiliary {p : Nat.Primes} (hp : (p : ℕ) = 3 ∨ (p : ℕ) = 5)
      (a : Anchor p) (had : a.bar.Adequate)
      (S : Finset Nat.Primes) (hm : p ∈ S) (hur : ∀ q ∉ S, a.bar.Ur q)
      (b : (q : S) → Gauge (a.bar.here q.val)) :
    ∃ e h : ℕ, e + (∑ q : S, (a.bar.here q.val).h0) + 1 = h ∧
      ∀ n : ℕ, 1 ≤ n →
      ∃ Q : Finset Nat.Primes, Q.card = h ∧ a.Aux S n Q ∧
      ∃ gs : Fin e → GQ, Anchor.Power b Q gs

end OAI.NumberTheory.RankCircuits.XL.Gal
