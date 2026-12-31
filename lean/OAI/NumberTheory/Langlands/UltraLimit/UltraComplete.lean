module

public import OAI.NumberTheory.Langlands.UltraLimit
import Mathlib.Topology.MetricSpace.Cauchy
import Mathlib.Topology.Algebra.Ring.Real

/-!
# Completeness of metric ultralimits

If each space is complete, or the ultrafilter is countably incomplete, the metric
ultralimit is complete.
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.UltraLimit

open Filter Set
open scoped NNReal

private theorem choose_center {X : Type*} [PseudoMetricSpace X] (x : ℕ → X)
    (s : ℝ≥0) {B : ℕ → ℝ} (hb : ∀ n, 0 < B n) (hlim : Tendsto B atTop (nhds 0))
    (P : ℕ → Prop) (hc : (∀ n, P n) → CompleteSpace X)
    (h : ∀ n m, P m → n ≤ m → (s:ℝ) * dist (x n) (x m) ≤ B n) :
    ∃ y, ∀ n, (∀ k ≤ n, P k) → (s:ℝ) * dist (x n) y ≤ B n := by
  classical
  by_cases hp : ∀ n, P n
  · rcases s.coe_nonneg.eq_or_lt with hs | hs
    · exact ⟨x 0, fun n _ => by rw [← hs, zero_mul]; exact (hb n).le⟩
    have hx : CauchySeq x := by
      rw [Metric.cauchySeq_iff']
      intro ε hε
      obtain ⟨n, hn⟩ := (hlim.eventually (gt_mem_nhds (mul_pos hs hε))).exists
      exact ⟨n, fun m hm => by
        rw [dist_comm, ← mul_lt_mul_iff_right₀ hs]
        exact lt_of_le_of_lt (h n m (hp m) hm) hn⟩
    have := hc hp
    obtain ⟨y, hy⟩ := cauchySeq_tendsto_of_complete hx
    refine ⟨y, fun n _ => le_of_tendsto
      (tendsto_const_nhds.mul (tendsto_const_nhds.dist hy)) ?_⟩
    filter_upwards [eventually_ge_atTop n] with m hm
    exact h n m (hp m) hm
  push Not at hp
  let k := Nat.find hp
  use x (k - 1)
  intro n hn
  have hnk : n < k := lt_of_not_ge fun hkn => Nat.find_spec hp (hn k hkn)
  exact h n (k - 1) (not_not.mp (Nat.find_min hp (show k - 1 < k by omega))) (by omega)

variable {ι : Type*} {X : ι → Type*} [∀ i, PseudoMetricSpace (X i)]
  {u : Ultrafilter ι} {s : ι → ℝ≥0} {o : ∀ i, X i}

private theorem completeSpace_of_local
    (R : ℕ → ι → Prop) (hR : ∀ n, ∀ᶠ i in u, R n i)
    (hc : ∀ i, (∀ n, R n i) → CompleteSpace (X i)) :
    CompleteSpace (UltraLimit u s o) := by
  obtain ⟨B, -, hb, hlim⟩ := exists_seq_strictAnti_tendsto (0:ℝ)
  apply Metric.complete_of_convergent_controlled_sequences B hb
  intro f hf
  let x (n : ℕ) := (f n).rep
  let P (m : ℕ) (i : ι) :=
    R m i ∧ ∀ n ∈ Iic m, (s i : ℝ) * dist (x n i) (x m i) ≤ B n
  have hP (m : ℕ) : ∀ᶠ i in u, P m i :=
    (hR m).and ((eventually_all_finite (finite_Iic m)).mpr fun n hn =>
      ((f n).represents_rep.tendsto_dist (f m).represents_rep).eventually
        (ge_mem_nhds (hf n n m le_rfl hn)))
  choose y hy using fun i => choose_center (fun n => x n i) (s i) hb hlim (fun m => P m i)
    (fun h => hc i fun n => (h n).1) (fun n m h => h.2 n)
  have h (n : ℕ) : ∀ᶠ i in u, (s i : ℝ) * dist (x n i) (y i) ≤ B n :=
    ((eventually_all_finite (finite_Iic n)).mpr fun m _ => hP m).mono (fun i => hy i n)
  have hyb : UltraBound u s o y :=
    (f 0).represents_rep.bound.trans (UltraBound.symm ⟨_, h 0⟩)
  refine ⟨mk y hyb, tendsto_iff_dist_tendsto_zero.mpr ?_⟩
  exact squeeze_zero (fun _ => dist_nonneg)
    (fun n => le_of_tendsto ((f n).represents_rep.tendsto_dist (represents_mk y hyb)) (h n)) hlim

public instance [∀ i, CompleteSpace (X i)] : CompleteSpace (UltraLimit u s o) :=
  completeSpace_of_local (fun _ _ => True) (fun _ => Eventually.of_forall fun _ => trivial)
    (fun _ _ => inferInstance)

/-- Completeness for a countably incomplete ultrafilter. -/
public theorem completeSpace_of_ci (h : ∃ g : ι → ℕ, Tendsto g u atTop) :
    CompleteSpace (UltraLimit u s o) :=
  let ⟨g, hg⟩ := h
  completeSpace_of_local (fun n i => n < g i) (fun n => hg.eventually (eventually_gt_atTop n))
    (fun i hi => (lt_irrefl _ (hi (g i))).elim)

end OAI.NumberTheory.Langlands.UltraLimit
