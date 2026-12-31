module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sleeve.Slot
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Shoaling

/-!
# Sticker mass and marks
-/

@[expose] public noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands
namespace LatticeModifications.Sleeve

open PIT Supply Filter Cube
open scoped Ac

open Cuisine
variable {I : Type} {M : Machine I} {s : PIT.Station I} {A : I → Tokens}
    {m : I → Marker} {x : Qty} {E : Battery M} {c : ℝ}

variable (h : Slot s A m x E c)
include h

lemma Slot.stationOpen : s.Open A := by
  refine ⟨h.lit.roleSpare, ?_⟩
  filter_upwards [h.lit.strip,h.lit.forMark] with i strip mfor
  apply (strip.regular.union mfor.regular).mono
  exact fun t ht => Finset.mem_union.mpr (or_iff_not_imp_right.mpr fun k =>
    Finset.mem_sdiff.mpr ⟨ht,k⟩)

open scoped Topology

lemma Slot.swell :
    Swell M s x (.word A E) (fun _ => x) m c := by
  have mss : Tendsto (fun i => weight M (.word A E) i * s.unit m i) s.U.f (𝓝 c) := by
    simp only [weight_word]
    exact h.tends
  refine ⟨?_, h.lit.white,mss⟩
  refine {
    approaches := ⟨h.lit.width.supports, .of_forall fun _ => h.lit.width.supports,
      .of_forall fun _ => le_rfl, tendsto_const_nhds⟩
    term := ?_
    allowed := ?_
    regular := ?_
    badge := ?_
    mass := PIT.bounded_above mss }
  · dsimp only
    rw [Batch.use_word]
    exact h.lit.allowed
  · filter_upwards [h.fare] with i wid j
    dsimp only
    rw [Batch.word_term]
    exact ⟨rfl,wid⟩
  · dsimp only
    rw [Batch.use_word]
    exact h.stationOpen
  · filter_upwards [h.lit.marked,h.lit.forMark,h.lit.gate] with i marked forMark gate
    refine ⟨fun j => ?_,forMark,gate⟩
    rw [Batch.word_term]
    exact marked.1

lemma Slot.swarm : Swarm s x (.word A E) := by
  have k := (h.repad (p := 0) le_rfl s.starts).swell
  refine { k.marked.swarm le_rfl k.white with
    width := ⟨_,h.lit.width,?_⟩ }
  apply Eventually.of_forall
  intro i j
  dsimp only
  rw [Batch.word_term]
  exact ⟨rfl,rfl⟩

lemma Slot.nonneg : 0 ≤ c :=
  le_of_tendsto_of_tendsto' tendsto_const_nhds h.tends fun i =>
    mul_nonneg ((M.bench i).rank_nonneg _) ((s.s i).unit_pos _).le
