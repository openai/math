module

public import OAI.NumberTheory.Langlands.LatticeModifications.Lander.Locator
public import OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

/-!
# Locating booklets mounted in two periods
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period

open Filter PIT Supply Lander
open Pillar (Orchard Annual Cash addC Button)
open scoped Ac

variable {I σ : Type} {M : Machine I} {p p' : Lamps M}
    {s : Station I} {h : Holders p} {h' : Holders p'} {O : Orchard σ}
    {q : Period s h O}

/-- Locker under a holder. -/
abbrev lock (h : Holders p) (i : I) : Locker (M.bench i) where
  C := (h i).C
  g := (h i).g
  shelf := (h i).shelf

/-- Second period over same deck and books. -/
structure Mount (q : Period s h O) (h' : Holders p') where
  lit (i : I) : (p' i).Lit
  c : I → Vacuum.RateCard
  booklet : Booklet h' q.b O.S
  W : ℝ

abbrev mounted (q : Period s h O) (k : q.Mount h') : Period s h' O where
  lit := k.lit
  c := k.c
  b := q.b
  booklet := k.booklet
  W := k.W
  D := q.D
  paint := q.paint

abbrev loc (q : Period s h O) (i : I) (α : Badges) :
    Locator (M.bench i) O.S ((q.b i).v α) where
  lock := lock h i
  acct := q.booklet.page α i

def Paired (q : Period s h O) (k : q.Mount h') :=
  ∀ᶠ i in s.U.f, ∀ α, q.loc i α = (q.mounted k).loc i α

variable {k : q.Mount h'}

lemma Paired.locks (e : q.Paired k) :
    ∀ᶠ i in s.U.f, lock h i = lock h' i :=
  e.mono fun _ z => congrArg Locator.lock (z ∅)

lemma Paired.full (e : q.Paired k) :
    ∀ᶠ t in s.U.f, ∀ α a P, (q.wallet t α).Full a P →
      ((q.mounted k).wallet t α).Full a
        (fun i => copyCut (lock h i) (lock h' i) (P i)) := by
  filter_upwards [q.D.epoch.eventually_iff.mp e] with t eq α a P full
  exact Locator.full (x := fun i => q.loc i α) (y := fun i => (q.mounted k).loc i α)
    (eq.mono fun _ z => z α) full

end OAI.NumberTheory.Langlands.LatticeModifications.Custodian.Period
