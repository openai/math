module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Plot
public import OAI.NumberTheory.Langlands.LatticeModifications.EagleBerth

/-!
# Fixed pairing

A clearance layout and unary counters, mounted together at some
stage of the plot. The validity criterion needs only weak overhead
fee stocks, which the plot will use for pricing. Full alignment
permits more conclusions later.

This file introduces syntax.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

structure Pairing (P : Site l y) extends Plot P where
  L : Layout P
  X : H.D.Rig
  Y : H.D.Rig
  i : σ.F.I
  u : σ.Deck false X i
  v : σ.Deck true Y i

variable {P : Site l y}

namespace Pairing

variable (q : Pairing P)

structure Valid (c : Census) (g : Sovereign) : Prop
    extends q.Approved c g where
  weak : q.L.Weak

abbrev m := q.σ.mount P.feather q.L.overhead q.i
abbrev prices := q.σ.prices P.feather q.L.overhead q.i

end Pairing

open Filter

lemma Plot.issuePairing (q : Plot P) {p : q.σ.F.I → Prop}
    (h : ∀ᶠ i in q.σ.F.bunker.skyfilter, p i)
    (X Y : q.H.D.Rig) :
    ∃ i, p i ∧ Nonempty (q.σ.Deck false X i) ∧ Nonempty (q.σ.Deck true Y i) := by
  exact @Eventually.exists _ _ _ q.σ.solid.policy.neBot
    (h.and ((q.σ.eventually_dock _).and (q.σ.eventually_dock _)))

end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
