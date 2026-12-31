module

public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Prod
public import Mathlib.Basic.Countable.Defs

/-!
# Extending partial homomorphisms

A simple graph-union argument used in constructing points of the
arithmetic tube.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Lift

/-- On a countable ring, to extend a partial homomorphism it suffices
to always be able to extend its graph to cover one more input. -/
lemma extend_graph {S T ι : Type} [Ring S] [Ring T] [Countable S]
    (G : ι → Subring (S × T))
    (unif : ∀ i y, (0, y) ∈ G i → y = 0)
    (extend : ∀ i x, ∃ j, G i ≤ G j ∧ ∃ y, (x, y) ∈ G j)
    (i : ι) :
    ∃ f : S →+* T, ∀ x y, (x, y) ∈ G i → f x = y := by
  obtain ⟨xs, hx⟩ := exists_surjective_nat S
  choose next step using extend
  let k : ℕ → ι := Nat.rec i fun n j => next j (xs n)
  have mono : Monotone (fun n => G (k n)) :=
    monotone_nat_of_le_succ fun n => (step _ (xs n)).1
  let H := ⨆ n, G (k n)
  have covers (x : S) : ∃ y, (x, y) ∈ H := by
    obtain ⟨n, rfl⟩ := hx x
    obtain ⟨y, hy⟩ := (step (k n) (xs n)).2
    exact ⟨y, le_iSup (fun m => G (k m)) (n+1) hy⟩
  choose f hf using covers
  have eq {x y} (h : (x, y) ∈ H) : f x = y := by
    have h' : (0, f x - y) ∈ H := by
      rw [← sub_self x]; exact H.sub_mem (hf x) h
    obtain ⟨n, hn⟩ := (Subring.mem_iSup_of_directed mono.directed_le).mp h'
    exact sub_eq_zero.mp (unif _ _ hn)
  let f' : S →+* T :=
    { toFun := f
      map_zero' := eq H.zero_mem
      map_one' := eq H.one_mem
      map_add' := fun x y => eq (H.add_mem (hf x) (hf y))
      map_mul' := fun x y => eq (H.mul_mem (hf x) (hf y)) }
  exact ⟨f', fun _ _ h => eq (le_iSup (fun m => G (k m)) 0 h)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Lift
