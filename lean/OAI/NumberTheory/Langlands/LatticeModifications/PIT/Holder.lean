module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mirror.Mirror
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Lighting

/-!
# Observation of gear cuts

Comparison register for raw testing on a positive word. A gadget measures cuts
in length, with a depth scalar semigroup. A holder lets us **display** some of its cut
operations in a lamp observation with length scaling. This passes e.g. incidence
and joint pull tests to the lamp in the defect metric.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open CategoryTheory.Langlands

open scoped Ac

variable {B : Bench}

/-- One raw year. -/
structure Holder (p : Lamp B) where
  C : Ac.{0}
  [abel : Abel C]
  [measured : Measured C]
  [tauDepth : TauDepth C]
  [semTensor : SemTensor C]
  [profileTensor : ProfileTensor C]
  g : Gadget B.N C
  width : ℝ
  pos : 0 < width
  alpha : ℝ → Scalar p.C
  shelf : Mirror.Shelf g.c
  showCut {X : B.N} : g.c.Cut X → p.Cut X

attribute [instance] Holder.abel Holder.measured Holder.tauDepth Holder.semTensor Holder.profileTensor

namespace Holder

variable {p : Lamp B} (h : Holder p)

abbrev gear : Mirror.Gear where
  N := B.N
  C := h.C
  g := h.g

abbrev c := h.g.c

abbrev sal {X : B.N} (A : h.c.Cut X) := h.shelf.sal A

structure Valid : Prop where
  rank (X : B.N) : h.c.rank X = B.rank X
  compat (t : ℝ) : p.Compatible (h.alpha t)
  top (X : B.N) : h.showCut (X := X) ⊤ = ⊤
  bot (X : B.N) : h.showCut (X := X) ⊥ = ⊥
  inf {X : B.N} {A A' : h.c.Cut X} : h.sal A → h.sal A' →
    h.showCut (A ⊓ A') = h.showCut A ⊓ h.showCut A'
  sup {X : B.N} {A A' : h.c.Cut X} : h.sal A → h.sal A' →
    h.showCut (A ⊔ A') = h.showCut A ⊔ h.showCut A'
  sal_push (t : ℝ) {X : B.N} {A : h.c.Cut X} : h.sal A → h.sal ((tau t _).push A)
  sal_pull (t : ℝ) {X : B.N} {A : h.c.Cut X} : h.sal A → h.sal ((tau t _).pull A)
  map {X Y : B.N} (f : Mor X Y) {A : h.c.Cut X} : h.sal A →
    h.showCut (h.c.map f A) = (p.eval.map f).push (h.showCut A)
  comap {X Y : B.N} (f : Mor X Y) {A : h.c.Cut Y} : h.sal A →
    h.showCut (h.c.comap f A) = (p.eval.map f).pull (h.showCut A)
  push (t : ℝ) {X : B.N} {A : h.c.Cut X} : h.sal A →
    h.showCut ((tau t _).push A) = ((h.alpha t).app _).push (h.showCut A)
  pull (t : ℝ) {X : B.N} {A : h.c.Cut X} : h.sal A →
    h.showCut ((tau t _).pull A) = ((h.alpha t).app _).pull (h.showCut A)
  wr {X : B.N} {A : h.c.Cut X} (Y : B.N) : h.sal A →
    h.showCut (h.c.wr A Y) = p.wr (h.showCut A) Y
  length {X : B.N} {A : h.c.Cut X} : h.sal A →
    p.factor * (len p.C).sb (h.showCut A) = h.c.size A / h.width

end Holder

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
