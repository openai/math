module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Windlass
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Goods
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.Buffer
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Tied sacks from Swells

The marker eligibility condition from nonzero mass.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
namespace Swell

open Supply Filter PIT Sack
open scoped Topology

variable {I : Type} {M : Machine I} {s : Station I}

def tied (a : Batch M.N) (y : I → Qty) (m : I → Marker) : Sack M :=
  ⟨a,y,fun i _ => m i⟩

variable {x : Qty} {a : Batch M.N} {y : I → Qty} {m : I → Marker} {c : ℝ}
variable {Y : I → Tokens}

lemma sack_mass {b : Sack M} (mono : b.Mono s m) :
    b.mass s =ᶠ[s.U.f] fun i => weight M b.box i * s.unit m i := by
  filter_upwards [mono] with i h
  simp only [Sack.mass, weight, Finset.sum_mul,h]
  rfl

variable (h : Swell M s x a y m c)
include h

lemma mass_nn : 0 ≤ c :=
  ge_of_tendsto h.mass (.of_forall fun _ =>
    mul_nonneg (weight_nonneg ..) (Scale.unit_pos ..).le)

lemma tied_valid : (tied (M := M) a y m).Valid s x c where
  approaches := h.marked.approaches
  allowed := h.marked.allowed
  spare := h.marked.regular.spare
  term := by
    filter_upwards [h.marked.term,h.marked.badge] with i t b j
    exact ⟨(t j).1,(t j).2,b.1 j,b.2.1.1,b.2.2⟩
  converges := h.mass.congr' (sack_mass (m := m) (.of_forall fun _ _ => rfl)).symm

lemma tied_serene : (tied (M := M) a y m).Serene s :=
  h.marked.regular.regular

lemma tall : High s m :=
  h.marked.badge.mono fun _ h => h.2.1.2.1

lemma marker_used (hc : 0 < c) :
    ∀ᶠ i in s.U.f, (m i).word ⊆ a.use i := by
  filter_upwards [h.marked.badge,h.mass.eventually (lt_mem_nhds hc)] with i b u
  obtain ⟨j⟩ : Nonempty (a i).idx := by
    by_contra! e
    simp [weight] at u
  exact (b.1 j).subset.trans (a.subset_use i j)

lemma tied_fits (hc : 0 < c)
    (dis : ∀ᶠ i in s.U.f, Disjoint (a.use i) (Y i))
    (bef : s.Before Y (fun i => (m i).word)) :
    (tied (M := M) a y m).FitsMono s Y m where
  fit := (dis.and bef).mono fun _ ⟨d,b⟩ => ⟨d,fun _ => b⟩
  mono := .of_forall fun _ _ => rfl
  ok := (h.marked.badge.and bef).mono fun _ ⟨t,b⟩ => ⟨t.2.1.1,t.2.2,b⟩
  allowed := h.marked.allowed.mono (h.marker_used hc)
  spare := h.marked.regular.spare.mono (h.marker_used hc)

lemma retie {b : Sack M}
    (v : b.Valid s x c) (mono : b.Mono s m) (serene : b.Serene s) :
    Swell M s x b.box b.year m c := by
  have mass := v.converges.congr' (sack_mass mono)
  refine ⟨{
    approaches := v.approaches
    allowed := v.allowed
    term := v.term.mono fun _ t j => ⟨(t j).1,(t j).2.1⟩
    regular := ⟨v.spare,serene⟩
    mass := bounded_above mass
    badge := ?_
  }, h.white,mass⟩
  filter_upwards [h.marked.badge,v.term,mono] with i e t m
  refine ⟨fun j => ?_,e.2⟩
  rw [← m j]
  exact (t j).2.2.1

end Swell
end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine
