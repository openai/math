module

public import Mathlib.Topology.Instances.ENNReal.Lemmas
public import Mathlib.Topology.Semicontinuity.Basic

/-!
# Minimizing lower semicontinuous submodular functions

A limsup argument on lattices with monotone convergence.
-/

@[expose] public section

namespace OAI.Optimization.Langlands
open Set Filter
open scoped ENNReal Topology

variable {X : Type*} [Lattice X] [TopologicalSpace X] {s : Set X}

/-- Sublattice where monotone sequences converge to their supremum/infimum. -/
structure IsMonotoneComplete (s : Set X) : Prop where
  sup_mem : ∀ {x y}, x ∈ s → y ∈ s → x ⊔ y ∈ s
  inf_mem : ∀ {x y}, x ∈ s → y ∈ s → x ⊓ y ∈ s
  up : ∀ {x : ℕ → X}, Monotone x → (∀ n, x n ∈ s) →
    ∃ y ∈ s, Tendsto x atTop (𝓝 y) ∧ IsLUB (range x) y
  down : ∀ {x : ℕ → X}, Antitone x → (∀ n, x n ∈ s) →
    ∃ y ∈ s, Tendsto x atTop (𝓝 y) ∧ IsGLB (range x) y

private def tailJoin (x : ℕ → X) : ℕ → ℕ → X
| n, 0 => x n
| n, k+1 => x n ⊔ tailJoin x (n+1) k

omit [TopologicalSpace X] in
private theorem tailJoin_mono (x : ℕ → X) (n : ℕ) : Monotone (tailJoin x n) := by
  apply monotone_nat_of_le_succ
  intro k
  induction k generalizing n with
  | zero => rw [tailJoin, tailJoin]; exact le_sup_left
  | succ k ih =>
    rw [tailJoin.eq_2 x n (k+1), tailJoin.eq_2 x n k]
    exact sup_le_sup_left (ih _) _

/-- A lower semicontinuous function, submodular on low-cost points, has a minimizer. -/
theorem IsMonotoneComplete.exists_min (hs : IsMonotoneComplete s) {f : X → ℝ≥0∞}
    (hf : LowerSemicontinuous f) {C : ℝ≥0∞} (hne : ∃ x ∈ s, f x < C)
    (hsub : ∀ x ∈ s, ∀ y ∈ s, f x < C → f y < C →
      f (x ⊔ y) + f (x ⊓ y) ≤ f x + f y) :
    ∃ x ∈ s, ∀ y ∈ s, f x ≤ f y := by
  let a := ⨅ x ∈ s, f x
  have ha (x) (hx : x ∈ s) : a ≤ f x := iInf₂_le x hx
  have hac : a < C := by obtain ⟨x, hx, hx'⟩ := hne; exact (ha x hx).trans_lt hx'
  obtain ⟨b, hanti, hb, hb'⟩ := exists_seq_strictAnti_tendsto' hac
  have ha' : a ≠ ∞ := (hac.trans_le le_top).ne
  have h (n : ℕ) : ∃ x ∈ s, f x + b (n+1) < b n + a := by
    rw [add_comm (b n) a]
    have : (⨅ x ∈ s, f x) + b (n+1) < a + b n :=
      (ENNReal.add_lt_add_iff_left ha').mpr (hanti (Nat.lt_succ_self n))
    simpa only [ENNReal.iInf_add, iInf_lt_iff, exists_prop] using this
  choose x hx hx' using h
  have hfx (n : ℕ) : f (x n) ≤ b n :=
    (ENNReal.add_le_add_iff_right ha').mp ((add_le_add le_rfl (hb (n+1)).1.le).trans (hx' n).le)
  have ht (n k : ℕ) : tailJoin x n k ∈ s ∧ f (tailJoin x n k) ≤ b n := by
    induction k generalizing n with
    | zero => rw [tailJoin]; exact ⟨hx _, hfx _⟩
    | succ k ih =>
      rw [tailJoin]
      obtain ⟨hy, hfy⟩ := ih (n+1)
      refine ⟨hs.sup_mem (hx n) hy, (ENNReal.add_le_add_iff_right ha').mp ?_⟩
      have hh := hsub _ (hx n) _ hy ((hfx n).trans_lt (hb n).2) (hfy.trans_lt (hb _).2)
      exact (add_le_add le_rfl (ha _ (hs.inf_mem (hx n) hy))).trans
        (hh.trans ((add_le_add le_rfl hfy).trans (hx' n).le))
  choose y hy hy' hu using fun n ↦ hs.up (tailJoin_mono x n) (fun k ↦ (ht n k).1)
  have hmy : Antitone y := by
    apply antitone_nat_of_succ_le
    intro n
    apply (hu (n+1)).2
    rintro _ ⟨k, rfl⟩
    exact le_sup_right.trans (show x n ⊔ _ ≤ y n from
      (tailJoin.eq_2 x n k).ge.trans ((hu n).1 (mem_range_self _)))
  have hfy (n : ℕ) : f (y n) ≤ b n :=
    (hf.isClosed_preimage (b n)).mem_of_tendsto (hy' n) (.of_forall fun k ↦ (ht n k).2)
  obtain ⟨z, hz, hz', -⟩ := hs.down hmy hy
  have hzmin : f z ≤ a := hf.isClosed_epigraph.mem_of_tendsto
    (hz'.prodMk_nhds hb') (.of_forall hfy)
  exact ⟨z, hz, fun _ hp ↦ hzmin.trans (ha _ hp)⟩

end OAI.Optimization.Langlands
