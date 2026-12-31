module

public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Step
public import OAI.NumberTheory.Langlands.LatticeModifications.Stamen.Cast
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.NumberTheory.Langlands.AFBasic
import OAI.NumberTheory.Langlands.UltralimitLengthConvergence

/-!
# Carrying slit estimates

Time here is measured by the image of an endomorphism in the
step: a price label for a slit. The price relation is propagated
from the individual years. It can then be used to track relative
length loss through normalized packet expansion at a fixed slit.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Stamen
open PIT Bench Sweep Filter
open scoped Ac Topology

section
variable {C : Ac.{0}} [Abel C]

abbrev interval (v : C) (t : Scalar C) : Sb v := (t.app v).range

variable {v v' : C} (t : Scalar C)

lemma interval_le (f : Mor v v') :
    f.push (interval v t) ≤ interval v' t := by
  have n : f ≫ₐ t.app v' = t.app v ≫ₐ f := t.natural f
  rw [interval, ← Mor.range_seq, ← n]
  exact Mor.range_seq_le ..

lemma interval_push {f : Mor v v'} (h : f.Epic) :
    f.push (interval v t) = interval v' t := by
  have n : f ≫ₐ t.app v' = t.app v ≫ₐ f := t.natural f
  rw [interval, ← Mor.range_seq, ← n, Mor.range_seq, h.range, Mor.push_top]

variable [Measured C]

def Reads (t : Scalar C) (e : ℝ) (v : C) :=
  rk (interval v t) = e * len C v

end

variable {I : Type} {U : UFrame I} {B : I → Bench} [Serre.Available.{0}]
    {s : Setting U B} (x : thread U B) (r : ∀ i, Source (s.H i))

lemma interval_beam :
    interval (s.see x) (beamCast U s.H r) = panel (s := s) x r :=
  range_beamCast ..

lemma reads {e : ℝ} (h : ∀ᶠ i in U.f, Reads (r i) e ((s.eye i).eval (x.1 i))) :
    Reads (beamCast U s.H r) e (s.see x) := by
  rw [Reads, interval_beam, panel]
  refine tendsto_nhds_unique ((U.ranked_transfers _).sb _ _) ?_
  refine ((U.ranked_transfers (fun i => (s.H i).C) (s.see x)).const_mul _).congr' ?_
  exact h.mono fun i hi => hi.symm
end OAI.NumberTheory.Langlands.LatticeModifications.Stamen
