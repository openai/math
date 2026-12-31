module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Bundles
import OAI.NumberTheory.Langlands.LatticeModifications.Supply.WordOps

/-!
# Fits to pieces
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply Filter

variable {I : Type}

open Cube

variable {n : ℕ} (Y : Fin n → I → Tokens)

lemma axis_within (j : Fin n) (i : I) : Y j i ⊆ full Y i :=
  fun _ t => Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, t⟩

lemma fill_within (v : Vtx n) (i : I) : fill Y v i ⊆ full Y i := by
  intro t h
  obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp h
  exact axis_within Y j i hj

lemma fill_after {u v : Vtx n} {j} (e : Step u v j) (i : I) :
    fill Y v i = fill Y u i ∪ Y j i := by
  ext t
  simp only [fill, Finset.mem_biUnion, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
    true_and]
  constructor
  · rintro ⟨k,vk,h⟩
    by_cases p : k = j
    · subst k; exact .inr h
    exact .inl ⟨k,(e.same _ p).trans vk,h⟩
  · rintro (⟨k,uk,h⟩ | h)
    · have p : k ≠ j := by rintro rfl; rw [e.src] at uk; contradiction
      exact ⟨k,(e.same _ p).symm.trans uk,h⟩
    · exact ⟨j,e.tgt,h⟩

variable {Y} {s : Station I} {w : Qty} {A B C : I → Tokens} {m : I → Marker}

lemma Walks.disjoint_fill (h : Walks s w Y) {u : Vtx n} {j} (e : u j = false) :
    ∀ᶠ i in s.U.f, Disjoint (Y j i) (PIT.fill Y u i) :=
  h.disjoint (b := Finset.univ.filter (fun k => u k)) (by simp [e])

lemma Fits.shrink (p : Fits s A m B) (e : ∀ᶠ i in s.U.f, C i ⊆ B i) :
    Fits s A m C where
  disj := by
    filter_upwards [p.disj,e] with i h s
    exact h.mono_right s
  before := by
    filter_upwards [p.before,e] with i h s
    exact h.mono s (fun _ z => z)

lemma Fits.axis (p : Fits s A m (full Y)) (j) :
    Fits s A m (Y j) :=
  p.shrink (Eventually.of_forall (axis_within Y j))

lemma Fits.fill (p : Fits s A m (full Y)) (v) :
    Fits s A m (PIT.fill Y v) :=
  p.shrink (Eventually.of_forall (fill_within Y v))

lemma Fits.after_fill (p : Fits s A m (full Y)) (h : Walks s w Y)
    {u : Vtx n} {j} (e : u j = false) :
    Fits s (fun i => A i ∪ PIT.fill Y u i) m (Y j) where
  before := (p.axis j).before
  disj := by
    filter_upwards [(p.axis j).disj, h.disjoint_fill e] with i a b
    exact Finset.disjoint_union_left.mpr ⟨a,b.symm⟩

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
