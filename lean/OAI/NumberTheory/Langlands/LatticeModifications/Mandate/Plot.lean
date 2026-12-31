module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.Track
public import OAI.NumberTheory.Langlands.LatticeModifications.Summit
public import OAI.NumberTheory.Langlands.LatticeModifications.Price

/-!
# Plot beneath the mount

A fixed-choice plot: headed track, one footprint, sovereign choice. We use
this as the pivot for the layers (economics, price appointment, numerical
warranty). There are still a number of choices to be made from here for
the various applications. All bills across this plot on the era wheel
(resp. across all plots on the raw wheel) apply simultaneously with
the same choices driving the downstream.

This file concerns syntax.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Mandate

open Wall Supply

variable {K : Type} [Field K] [NumberField K] {S : FieldSetup K}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

set_option backward.isDefEq.respectTransparency.types false in
structure Plot (P : Site l y) where
  H : Head P
  T : Track H
  Ω : Worth.Mask S
  σ : Summit T.path Ω

namespace Plot

variable {P : Site l y} (q : Plot P)

structure Approved (c : Census) (g : Sovereign) : Prop where
  head : q.H.Good c
  path : q.T.Good
  pos : 0 < Worth.mass q.Ω q.Ω
  accept : g.accept q.σ

variable {c : Census} {g : Sovereign}

lemma issue {H : Head P} {T : Track H}
    (hp : P.Good) (hh : H.Enough c g.min) (ht : T.Good) (hg : g.Reigns)
    {Ω : Worth.Mask S} (hpΩ : 0 < Worth.mass Ω Ω) (hΩ : (Ω : Set _).Nonempty)
    {ν} (h : (l.imprint hΩ).Average ν) :
    ∃ σ, (Plot.mk H T Ω σ).Approved c g := by
  obtain ⟨σ,a⟩ := hg.issue T.path hΩ h ht (hh.high H.rise.base) hp.dim
  exact ⟨σ,hh.toGood,ht,hpΩ,a⟩


end Plot
end OAI.NumberTheory.Langlands.LatticeModifications.Mandate
