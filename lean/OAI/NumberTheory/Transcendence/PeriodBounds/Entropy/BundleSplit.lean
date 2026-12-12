module

public import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.Calculus
import OAI.NumberTheory.Transcendence.PeriodBounds.Entropy.ProductProjection

/-!
# Splitting simultaneous families

A consequence of the split tensor law: if a closed convex constraint
on families of states is preserved by each simultaneous flip operation,
it is preserved by simultaneous splitting.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open scoped unitInterval

variable [Digit] {A : Arena} [SplitLaw] {ι : Type*} {Q K : Type}

private theorem encode (s : Finset ι) :
    ∃ (R L : Type) (E : (ι → A (Q × K)) → A (R × L)),
      (∀ x y i, i ∈ s → dist (x i) (y i) ≤ dist (E x) (E y)) ∧
      (∀ x y t, chord (E x) (E y) t = E (fun i => chord (x i) (y i) t)) ∧
      (∀ x n, A.flipPair n (E x) = E (A.flipPair n ∘ x)) ∧
      (∀ x, splitState (E x) = E (splitState ∘ x)) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨Unit, Unit, fun _ => A.anchor _ 0, by simp, fun _ _ _ => ?_,
      fun _ _ => ?_, fun _ => ?_⟩ <;> exact Subsingleton.elim ..
  | @insert i s _ ih =>
    obtain ⟨R, L, E, h₁, h₂, h₃, h₄⟩ := ih
    refine ⟨Q × R, K × L, fun x => run (Equiv.prodProdProdComm ..) (x i ⊠ E x),
      ?_, ?_, ?_, ?_⟩
    · intro x y j hj
      rw [dist_run]
      rcases Finset.mem_insert.mp hj with rfl | h
      · exact Split.left_le ..
      · exact (h₁ x y j h).trans (Split.right_le ..)
    · intro x y t
      rw [← run_chord, chord_pack (x i) (y i) (E x) (E y), h₂]
    · intro x n
      rw [A.flipPair_pack, h₃]
      rfl
    · intro x
      rw [split_tensor, h₄]
      rfl

theorem split_preserves_family [Finite ι] {s : Set (ι → A (Q × K))}
    (hc : IsClosed s)
    (hg : ∀ x ∈ s, ∀ y ∈ s, ∀ t : I, (fun i => chord (x i) (y i) t) ∈ s)
    (hf : ∀ n, ∀ x ∈ s, A.flipPair n ∘ x ∈ s)
    (x) (hx : x ∈ s) : splitState ∘ x ∈ s := by
  let := Fintype.ofFinite ι
  obtain ⟨R, L, E, h₁, h₂, h₃, h₄⟩ := encode (A := A) (Q := Q) (K := K) (ι := ι) Finset.univ
  have hg' : Geoconvex (E '' s) := by
    rintro _ ⟨u, hu, rfl⟩ _ ⟨v, hv, rfl⟩ t
    exact ⟨_, hg u hu v hv t, (h₂ ..).symm⟩
  have hf' (n : ℕ) : Set.MapsTo (A.flipPair n) (E '' s) (E '' s) := by
    rintro _ ⟨u, hu, rfl⟩
    exact ⟨_, hf n u hu, (h₃ ..).symm⟩
  have h : splitState (E x) ∈ closure (E '' s) :=
    split_preserves isClosed_closure hg'.closure
      (fun n => (hf' n).closure (A.isometry_flipPair n).continuous)
      (subset_closure ⟨_, hx, rfl⟩)
  rw [h₄] at h
  rw [← hc.closure_eq]
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨_, ⟨y, hy, rfl⟩, hd⟩ := Metric.mem_closure_iff.mp h ε hε
  refine ⟨y,hy,lt_of_le_of_lt ?_ hd⟩
  exact (dist_pi_le_iff dist_nonneg).mpr fun i => h₁ _ _ i (Finset.mem_univ ..)
