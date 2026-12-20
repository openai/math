module

public import OAI.NumberTheory.ShaFiniteness.Ops.Paving
public import OAI.NumberTheory.ShaFiniteness.Flags.LayeredEq

/-!
# Selecting chain boundaries
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness
open OAI.NumberTheory.HeckeWeil.AR Filter Topology

variable {X : Type*} [Flags X]

lemma exists_tendsto_cut {A : ℕ → X} {x : X} (h : Tendsto A atTop (𝓝 x)) (t) :
    ∃ u : ℕ → ℝ, Tendsto (fun n => cut (A n) (u n)) atTop (𝓝 (cut x t)) := by
  have c : ∃ᶠ s in 𝓝[≤] t, ContinuousAt (cut x) s :=
    frequently_nhdsLE_of_ae ((countable_cut x).measure_zero _) t
  let d n s := dist (cut (A n) s) (cut x t)
  let δ (n : ℕ) : ℝ := 1 / (n+1)
  have l : Tendsto δ atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu using fun n =>
    exists_lt_of_ciInf_lt (lt_add_of_pos_right (iInf (d n)) (show 0 < δ n by unfold δ; positivity))
  refine ⟨u, Metric.tendsto_nhds.mpr fun ε he => ?_⟩
  obtain ⟨s,cs,k⟩ := (c.and_eventually
    (Metric.tendsto_nhds.mp (cut_left x t) ε he)).exists
  have a : Tendsto (fun n => d n s + δ n) atTop (𝓝 (dist (cut x s) (cut x t) + 0)) :=
    (((continuousAt_cut cs).tendsto.comp (h.prodMk_nhds tendsto_const_nhds)).dist
      tendsto_const_nhds).add l
  rw [add_zero] at a
  filter_upwards [a.eventually (gt_mem_nhds k)] with n hn
  have b : BddBelow (Set.range (d n)) := ⟨0, by rintro _ ⟨_,rfl⟩; exact dist_nonneg⟩
  exact (hu n).trans (lt_of_le_of_lt (add_le_add (ciInf_le b s) le_rfl) hn)

namespace Ops.Paving
variable {x : X} (p : Paving x)

abbrev Edge := Fin (p.grid.n+1)

lemma cut_upper (t) : ∃ j, p.chain j = cut p.upper t := by
  rw [upper, lower, cut_shift]
  exact (p.grid.supports_round x).cases_cut (P := fun W => ∃ j, p.chain j = W)
    ⟨_,p.chain_zero⟩ ⟨_,p.chain_last⟩
    (fun i => ⟨_, (p.grid.cut_round _ i).symm⟩) _

lemma exists_boundary {A : ℕ → X} (P : ∀ n, Paving (A n))
    (h : Tendsto (fun n => (P n).upper) atTop (𝓝 x)) (t) :
    ∃ j : ∀ n, (P n).Edge, Tendsto (fun n => (P n).chain (j n)) atTop (𝓝 (cut x t)) := by
  obtain ⟨u,k⟩ := exists_tendsto_cut h t
  choose j e using fun n => (P n).cut_upper (u n)
  exact ⟨j,by simp_rw [e]; exact k⟩

lemma gr_top (i) : p.gr i ⊤ = p.hi i := by simp [gr, p.lo_le_hi]
lemma gr_bot (i) : p.gr i ⊥ = p.lo i := by simp [gr]

/-- Bins on or above the boundary score (i.e., inside the cut). -/
def tail (j : p.Edge) : Finset p.Index := Finset.univ.filter (fun i => j ≤ i.castSucc)

lemma gr_inf_chain (i W j) :
    p.gr i (W ⊓ p.chain j) = if i ∈ p.tail j then p.gr i W else p.lo i := by
  simp only [tail, Finset.mem_filter, Finset.mem_univ, true_and, gr]
  split
  next h => rw [inf_assoc, inf_eq_right.mpr (show p.hi i ≤ p.chain j from p.antitone h)]
  next h =>
    have e : p.chain j ≤ p.lo i := p.antitone (show i.castSucc < j from lt_of_not_ge h)
    exact sup_eq_right.mpr (inf_le_of_left_le (inf_le_of_right_le e))

lemma gr_chain (i j) :
    p.gr i (p.chain j) = if i ∈ p.tail j then p.hi i else p.lo i := by
  simpa only [top_inf_eq, gr_top] using p.gr_inf_chain i ⊤ j

lemma mass_tail (W j) :
    ∑ i ∈ p.tail j, p.mass i W = len (W ⊓ p.chain j) := by
  rw [← p.sum_mass, ← Finset.sum_filter_of_ne (s := Finset.univ) (p := fun i => i ∈ p.tail j)]
  · simp only [Finset.filter_mem_eq_inter, Finset.univ_inter]
    exact Finset.sum_congr rfl fun i hi => by rw [mass, mass, gr_inf_chain, ite_eq_left hi]
  · intro i _ ne
    by_contra h
    exact ne (by rw [mass, gr_inf_chain, ite_eq_right h, sub_self])

lemma sum_gap_gr (s : Finset p.Index) (W U) :
    ∑ i ∈ s, gap (p.gr i W) (p.gr i U) ≤ gap W U := by
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
    (fun i _ _ => gap_nonneg ..)) ?_
  rw [gap_eq W U, ← p.sum_mass, ← p.sum_mass, ← Finset.sum_sub_distrib]
  exact Finset.sum_le_sum fun i _ => by
    rw [mass, mass, sub_sub_sub_cancel_right, gap_eq]
    exact sub_le_sub_left (len_mono (le_inf (p.gr_mono i inf_le_left)
      (p.gr_mono i inf_le_right))) _

end Ops.Paving
end OAI.NumberTheory.ShaFiniteness
