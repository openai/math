module

public import OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots.Tour
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Same
import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Scope.Quake.Toll

/-!
# Using every site at a crossing

Pressure tests use pairs (compatible strings in the two orders),
rather than just a string in one of them. This tests on the
full domain without duplication: mate exists unique, at the limit
data and throughout a tail.

See also `../Sconce/Extinguish` for similar argument.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
open FieldSetup Filter

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {I : Type} {q : Filter I}
  {w : Word l} {r : Run I w}

lemma Gallery.complete {x : l.Quake} (h : Gallery x) : x.Complete :=
  Scope.Quake.Open.complete h.legal.orders

lemma Run.Valid.complete (h : r.Valid q) :
    ∀ᶠ i in q, ∀ z ∈ w.a.slots, ((r.v i).quake z).Complete := by
  refine (eventually_all_finset _).mpr fun z hz => ?_
  obtain ⟨_,d,_,_,near⟩ := Scope.Quake.Open.local_toll (w.gallery z hz).legal.orders
  filter_upwards [eventually_all.mpr (h.depth z hz · d)] with i hi
  exact (near ((r.v i).quake z) rfl (TagSynch.symm hi)).complete

lemma Run.Tour.complete (h : r.Tour q) :
    ∀ᶠ i in q, ∀ z ∈ w.a.slots, ((r.v i).quake z).Complete := by
  refine mem_iff_ultrafilter.mpr fun u hu => ?_
  obtain ⟨_,v⟩ := h ⟨u⟩ hu
  exact v.complete

end OAI.NumberTheory.Langlands.LatticeModifications.PressureRoots
