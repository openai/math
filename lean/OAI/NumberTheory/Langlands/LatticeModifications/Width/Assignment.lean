module

public import Mathlib.Algebra.Order.BigOperators.Expect
public import Mathlib.Basic.Real.Basic
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Tactic.Linarith

/-!
# Finite assignment duality for width samples

Direct proof: maximize univariate potential gap. Look at tight
edges. If Hall fails, improve by a small cone perturbation.
-/

public section

open scoped BigOperators

namespace OAI.NumberTheory.Langlands.LatticeModifications.Width

variable {X I J : Type} [Fintype I] [Fintype J]

private theorem exists_peak (x₀ : X)
    (a : I → X) (b : J → X) (size : Fintype.card I = Fintype.card J)
    (d : X → X → ℝ) (pos : ∀ x y, 0 ≤ d x y) :
    ∃ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) ∧
      ∀ g : X → ℝ, (∀ x y, g x - g y ≤ d x y) →
        ∑ i, (g (a i) - f (a i)) ≤ ∑ j, (g (b j) - f (b j)) := by
  let S : Set (X → ℝ) :=
    {f | f x₀ = 0} ∩ ⋂ x, ⋂ y, {f | f x - f y ≤ d x y}
  have mem (f : X → ℝ) : f ∈ S ↔ f x₀ = 0 ∧ ∀ x y, f x - f y ≤ d x y := by simp [S]
  have compact : IsCompact S := by
    apply (isCompact_univ_pi (fun x => isCompact_Icc (a := -d x₀ x) (b := d x x₀))).of_isClosed_subset
    · exact (isClosed_eq (continuous_apply _) continuous_const).inter
        (isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) continuous_const)
    · intro f hf x _
      obtain ⟨h, e⟩ := (mem f).mp hf
      exact ⟨by linarith [e x₀ x], by linarith [e x x₀]⟩
  let F (f : X → ℝ) : ℝ := ∑ i, f (a i) - ∑ j, f (b j)
  have hF : Continuous F := by unfold F; fun_prop
  have zero : (fun _ => 0) ∈ S := by simpa [mem] using pos
  obtain ⟨f, hf, peak⟩ := compact.exists_isMaxOn ⟨_, zero⟩ hF.continuousOn
  refine ⟨f, ((mem _).mp hf).2, fun g hg => ?_⟩
  have gn : (fun x => g x - g x₀) ∈ S :=
    (mem _).mpr ⟨sub_self _, fun x y => by linarith [hg x y]⟩
  have step : F _ ≤ _ := peak gn
  simp only [F, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, size] at step ⊢
  linarith

open Finset Filter Topology in
theorem assignment_dual [Nonempty X] (a : I → X) (b : J → X)
    (size : Fintype.card I = Fintype.card J)
    (d : X → X → ℝ) (pos : ∀ x y, 0 ≤ d x y) (zero : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z) :
    ∃ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) ∧
      ∃ e : I ≃ J, ∀ i, d (a i) (b (e i)) = f (a i) - f (b (e i)) := by
  classical
  obtain ⟨f, lip, peak⟩ := exists_peak (Classical.ofNonempty : X) a b size d pos
  refine ⟨f, lip, ?_⟩
  let N (i : I) : Finset J := univ.filter fun j => d (a i) (b j) = f (a i) - f (b j)
  suffices hall : ∀ s : Finset I, #s ≤ #(s.biUnion N) by
    obtain ⟨e, inj, edges⟩ :=
      (Finset.all_card_le_biUnion_card_iff_existsInjective' N).mp hall
    exact ⟨Equiv.ofBijective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨inj, size⟩),
      fun i => (Finset.mem_filter.mp (edges i)).2⟩
  -- Slack floor off the tight edges.
  obtain ⟨ε, εpos, slack⟩ : ∃ ε : ℝ, 0 < ε ∧
      ∀ i j, j ∉ N i → ε < d (a i) (b j) - (f (a i) - f (b j)) := by
    apply Filter.Eventually.exists (f := 𝓝[>] (0 : ℝ))
    refine Filter.Eventually.and self_mem_nhdsWithin ?_
    simp only [Filter.eventually_all]
    intro i j h
    apply (eventually_lt_nhds ?_).filter_mono nhdsWithin_le_nhds
    exact sub_pos.mpr ((lip _ _).lt_of_ne fun e =>
      h (mem_filter.mpr ⟨mem_univ _, e.symm⟩))
  intro s
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  -- Try raising f on a(s).
  let cone (x : X) (i : I) := f (a i) + ε - d (a i) x
  let g x := max (f x) (s.sup' hs (cone x))
  have bound (x : X) (r : ℝ) :
      g x ≤ r ↔ f x ≤ r ∧ ∀ i ∈ s, cone x i ≤ r := by
    simp only [g, max_le_iff, sup'_le_iff]
  have f_le (x : X) := ((bound x _).mp le_rfl).1
  have cone_le (x : X) := ((bound x _).mp le_rfl).2
  have glim : ∀ x y, g x - g y ≤ d x y := by
    intro x y
    rw [sub_le_iff_le_add, bound]
    refine ⟨by linarith [f_le y, lip x y], fun i hi => ?_⟩
    have := cone_le y i hi
    dsimp only [cone] at this ⊢
    linarith [tri (a i) x y]
  have src (i : I) : (if i ∈ s then ε else 0) ≤ g (a i) - f (a i) := by
    split
    · rename_i hi
      have := cone_le (a i) i hi
      simp [cone, zero] at this
      linarith
    · exact sub_nonneg.mpr (f_le _)
  have tgt (j : J) : g (b j) - f (b j) ≤ if j ∈ s.biUnion N then ε else 0 := by
    rw [sub_le_iff_le_add, bound]
    split
    · refine ⟨by linarith, fun i _ => ?_⟩
      unfold cone; linarith [lip (a i) (b j)]
    · rename_i hj
      refine ⟨by simp, fun i hi => ?_⟩
      have := slack i j fun h => hj (mem_biUnion.mpr ⟨i, hi, h⟩)
      unfold cone; linarith
  have h := (sum_le_sum (fun i _ => src i)).trans ((peak g glim).trans
    (sum_le_sum fun j _ => tgt j))
  rw [sum_ite_mem, sum_ite_mem, univ_inter, univ_inter, sum_const, sum_const,
    nsmul_eq_mul, nsmul_eq_mul] at h
  exact_mod_cast le_of_mul_le_mul_right h εpos

/-- Assignment bound via discrepancy against all Lipschitz potentials.
No strictness required; useful for truncated metrics. -/
theorem assignment [Nonempty X] (a : I → X) (b : J → X)
    (size : Fintype.card I = Fintype.card J)
    (d : X → X → ℝ) (pos : ∀ x y, 0 ≤ d x y) (zero : ∀ x, d x x = 0)
    (tri : ∀ x y z, d x z ≤ d x y + d y z)
    {c : ℝ} (bound : ∀ f : X → ℝ, (∀ x y, f x - f y ≤ d x y) →
      𝔼 i, f (a i) ≤ (𝔼 j, f (b j)) + c) :
    ∃ e : I ≃ J, 𝔼 i, d (a i) (b (e i)) ≤ c := by
  obtain ⟨f, lip, e, tight⟩ := assignment_dual a b size d pos zero tri
  refine ⟨e, ?_⟩
  simp_rw [tight]
  rw [Finset.expect_sub_distrib, Fintype.expect_equiv e _ (fun j => f (b j)) (fun i => rfl)]
  linarith [bound f lip]

end OAI.NumberTheory.Langlands.LatticeModifications.Width
