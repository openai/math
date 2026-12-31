module

public import OAI.NumberTheory.Langlands.Hasse
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Badge
public import OAI.NumberTheory.Langlands.VClosed.VClosed

/-!
# Accessibility of the cuts

A fully marked point exposed by a cut lies on a positive-effective-dimensional
stable closed locus, over all of which the complete matrix points are
markable. For the last sweep level we need no such hypothesis.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling
open AG Space GD Wall _root_.CategoryTheory

variable {R : Roster} {S : Shape R} {O : Layer S} {Y : Special O}

def CompactSupport (t : Y.gd.Pixel) : Prop :=
  ∀ {A : R.Alg} [PerfectRing A R.p], VClosed A → ∀ (y : Y.space A),
    (∀ P, point y P ∈ t.set) → ∀ x : S.atlas ⊤ A,
    (S.forget le_top).app x = O.spBase.app (Y.map.app y) →
    ∃ b : Badge S A, b.data = x

variable {s : Y.gd.Pixel} {r : ℕ}

def Hasse.Accessible (H : Hasse s r) : Prop :=
  ∀ i, i + 1 < r → ∀ (x : RootPt Y (baseAlg R.k)),
    point x.pt ⊥ ∈ (H.step i).set →
    point x.pt ⊥ ∉ (H.step (i+1)).set →
    ∃ t ≤ H.step i, CompactSupport t ∧
      ∃ y ∈ t.set, point x.pt ⊥ ∈ closure {y} ∧
        HasDim y (S.overhead O.level + r - i)

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling
