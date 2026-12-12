module

public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPBatch
public import OAI.NumberTheory.Transcendence.Deep.Absolute.PPPiece
public import OAI.NumberTheory.Transcendence.Deep.Absolute.WeaveExtend

/-!
# Right portion of the absolute comparison

Starting from fine finite-filtration U on SNC pairs,
extended to cells using h-descent, send to rational periods.
The comparison relation `Right` is a map (node `RightOK`);
we also give criteria for exhibiting witnesses.
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.Deep.Period

open Arith.Local Weave PP Deligne

variable (p : ℕ) [Fact p.Prime]

/-- Periods of generic valuation cohomology. -/
def Fraction : (RSeries p).coh.Rel (periods p) :=
  fun L X i => ViaFraction p (locH p L X i) (Cash p L X i)

/-- Periods via generic valuation cohomology. -/
def Right : (SSeries p).extend.coh.Rel (periods p) :=
  fun L X i s t =>
    ∃ r, cohMap (RSeries p).unit L X i r =
      cohMap (snSeries p).extend L X i s ∧ Fraction p L X i r t

class RightOK : Prop where
  good (p : ℕ) [Fact p.Prime] :
    Good (sAct p).extend.ops (periodsOps p) (Right p)

variable {p} {L : ℕ} {X : Cell (Sch p)} {i : ℤ}

lemma Reaches.right {s} {a} {z}
    (h : Reaches (L := L) X i s a) (hz : Stamp p L X i a z) :
    Right p L X i s (pay L z) :=
  ⟨_,h.symm,ViaFraction.of ⟨z,hz,rfl⟩⟩

end OAI.NumberTheory.Transcendence.Deep.Period
