module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Album.Powers
public import OAI.NumberTheory.Langlands.Recital
public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Setup.Leaf.Harvest

/-!
# Ring computation from powers
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Album

open CategoryTheory FundamentalCurve Sites Forms Lift CompactlySupported

variable {k : Type} [Field k] [Points k] {G : Ground} {H : Harmonic G.K}
  (A : Album k G H)
  {P Q : Permission G.Z} (d₀ : C_c(G.Pt, ℝ) →ₗ[ℝ] ℝ)
  (d : C_c(G.Pt, ℂ) →ₗ[ℂ] ℂ)

open Hyper

/-- Trial for coefficients (with `H.Labels` parameter matching `Prepared`). -/
def trial (P : Permission G.Z) :
    Trial ℝ (A.D P).Test (H.Labels G.Pt P) := (A.leaf P).trial

variable {A d₀} in
lemma Powers.domain_eq (p : A.Powers d₀) (P) :
    (A.leaf P).domain = H.balanced P d₀ :=
  SetLike.ext fun x => ((p.sound P).domain x.1 x.2).trans (H.mem_balanced ..).symm

/-- Site connectedness and harmonic inputs in addition to powers. -/
structure Plays : Prop extends A.Powers d₀ where
  whole (P : Permission G.Z) : Whole (A.D P).J
  trace : H.MixedTrace
  nt : Nontrivial H
  presented : H.Presented
  compat (f) : d (ccOfReal f) = d₀ f

variable {A d₀ d}

lemma Plays.prepared (p : A.Plays d₀ d) (P) :
    H.Prepared d₀ d (A.D P).J (A.trial P) where
  whole := p.whole P
  good := (p.sound P).good
  abundant := (p.sound P).abundant
  fibers := (p.sound P).fibers
  solve := by rw [← p.domain_eq]; exact ⟨(A.ready P).solve⟩
  detected := by rw [← p.domain_eq]; exact (p.sound P).columns
  trace := p.trace
  nontrivial := p.nt
  presented := p.presented
  compat := p.compat

lemma Powers.harvest [SplitResult] (p : A.Powers d₀) (P) : (A.leaf P).Harvest :=
  (p.sound P).harvest

lemma Plays.recital [SplitResult] (p : A.Plays d₀ d) (P) :
    Harmonic.Recital (p.prepared P) :=
  (p.prepared P).recital

/-- Realization map on each power and level. -/
abbrev Plays.play (p : A.Plays d₀ d) (P N) :=
  (p.prepared P).play N

end OAI.NumberTheory.Langlands.HeckeLFunctions.Album
