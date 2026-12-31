module

public import OAI.NumberTheory.Langlands.LatticeModifications.Hold.Seam
import OAI.NumberTheory.Langlands.LatticeModifications.Reroute
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Storage
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Guard
import OAI.NumberTheory.Langlands.LatticeModifications.TesterMat

/-!
A clear seam selected from passive permutations.
-/

@[expose] public section

set_option autoImplicit false
noncomputable section
open Filter

namespace OAI.NumberTheory.Langlands.LatticeModifications

open PIT
namespace Hold

variable {I : Type} {M : Machine I} {U : UFrame I}
variable {a b c : Batch M.N}

open Classical

def dart (a b : Batch M.N) : Tape M a b :=
  fun i => if h : Nonempty (PktPerm (a i) (b i)) then h.some.hom _ _ else 0

private def tail (a b : Batch M.N) : Tape M b a :=
  fun i => if h : Nonempty (PktPerm (a i) (b i)) then h.some.inv _ _ else 0

lemma Seam.dart (p : ∀ᶠ i in U.f, Nonempty (PktPerm (a i) (b i))) : Seam U (dart a b) := by
  refine ⟨fun r => ?_, tail a b, fun r => ?_, ?_, ?_⟩
  · filter_upwards [p] with i h k l
    change (Guard.ofRegion r).accepts i (((Hold.dart a b).val i).at k l)
    simp only [Hold.dart, Tape.val, dite_eq_left h, PktPerm.hom]
    by_cases e : h.some.reindex k = l
    · subst l
      rw [Mat.rows_same]
      exact (Guard.ofRegion_clear r (h.some.iso k)).1.ofEq _
    · rw [Mat.rows_ne _ _ e]; exact (Guard.coherent_ofRegion _).zero ..
  · filter_upwards [p] with i h k l
    change (Guard.ofRegion r).accepts i (((tail a b).val i).at k l)
    simp only [tail, Tape.val, dite_eq_left h, PktPerm.inv]
    by_cases e : h.some.reindex l = k
    · subst k
      rw [Mat.cols_same]
      exact (Guard.ofRegion_clear r (h.some.iso l)).2.ofEq _
    · rw [Mat.cols_ne _ _ e]; exact (Guard.coherent_ofRegion _).zero ..
  · filter_upwards [p] with i h
    simp only [Tape.seq, Tape.val, Hold.dart, tail, dite_eq_left h]
    exact PktPerm.hom_inv ..
  · filter_upwards [p] with i h
    simp only [Tape.seq, Tape.val, Hold.dart, tail, dite_eq_left h]
    exact PktPerm.inv_hom ..

end Hold

end OAI.NumberTheory.Langlands.LatticeModifications
