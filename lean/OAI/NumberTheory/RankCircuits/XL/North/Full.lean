module
public import OAI.NumberTheory.RankCircuits.XL.North.Pole
public import Mathlib.Analysis.Normed.Unbundled.RingSeminorm
import Mathlib.Analysis.Normed.Unbundled.SpectralNorm

/-! Completeness transfer lemmas for fields with a nonarchimedean absolute value. -/

public section
noncomputable section
namespace OAI.NumberTheory.RankCircuits.XL.North.Over
open Function Filter Topology

variable (p : Nat.Primes)

variable {L : Type*} [Field L] (u : AbsoluteValue L ℝ)

/-- Geometric-series completeness. -/
@[expose] def Total (K : Subfield L) : Prop :=
  ∀ b : ℝ, 0 < b → b < 1 → ∀ s : ℕ → L,
  (∀ n, s n ∈ K ∧ u (s (n+1) - s n) ≤ b ^ n) →
    ∃ x ∈ K, ∀ n : ℕ, u (x - s n) ≤ b ^ n

section
variable {A : Type*} [NormedField A] [IsUltrametricDist A]

lemma total_iff (K : Subfield A) :
    Total (NormedField.toAbsoluteValue A) K ↔ CompleteSpace K := by
  constructor
  · intro h
    let b : ℝ := 1/2
    have hb : 0 < b := by unfold b; norm_num
    have hb' : b < 1 := by unfold b; norm_num
    apply Metric.complete_of_convergent_controlled_sequences (b^·) (fun n => pow_pos hb _)
    intro s hs
    obtain ⟨x,hx,H⟩ := h b hb hb' (fun n => s n) fun n =>
      ⟨(s n).2, by simpa only [dist_eq_norm] using! (hs n (n+1) n (by omega) le_rfl).le⟩
    refine ⟨⟨x,hx⟩, Metric.tendsto_atTop.mpr fun ε he => ?_⟩
    obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he hb'
    refine ⟨N, fun n hn => ?_⟩
    rw [dist_comm, dist_eq_norm]
    exact (H n).trans_lt ((pow_le_pow_of_le_one hb.le hb'.le hn).trans_lt hN)
  · intro _ b hb hb' s hs
    let t (n : ℕ) : K := ⟨s n, (hs n).1⟩
    have ht {n m : ℕ} (hm : m ≥ n) : dist (t m) (t n) ≤ b ^ n := by
      induction m, hm using Nat.le_induction with
      | base => rw [dist_self]; exact pow_nonneg hb.le _
      | succ m hm ih =>
        apply (IsUltrametricDist.dist_triangle_max _ (t m) _).trans
        refine max_le ?_ ih
        rw [dist_eq_norm]
        exact (hs m).2.trans (pow_le_pow_of_le_one hb.le hb'.le hm)

    have hc : CauchySeq t := Metric.cauchySeq_iff'.mpr fun ε he => by
      obtain ⟨N,hN⟩ := exists_pow_lt_of_lt_one he hb'
      exact ⟨N, fun m hm => (ht hm).trans_lt hN⟩
    obtain ⟨x,hx⟩ := cauchySeq_tendsto_of_complete hc
    refine ⟨x,x.2,fun n => ?_⟩
    change ‖x - t n‖ ≤ _
    rw [← dist_eq_norm]
    exact le_of_tendsto (hx.dist tendsto_const_nhds) ((eventually_ge_atTop n).mono fun m hm => ht hm)

end

theorem total_transfer {K : Subfield L} (hu : IsNonarchimedean u)
    (ht : Total u K) (hn : ∃ x ∈ K, 1 < u x) :
    (∀ [Algebra.IsAlgebraic K L] (g : Gal(L/K)) (x : L), u (g x) = u x) ∧
    (∀ (F : IntermediateField K L) [FiniteDimensional K F], Total u F.toSubfield) := by
  let := u.toNormedField
  have : IsUltrametricDist L := by
    constructor
    intro x y z
    rw [dist_eq_norm, dist_eq_norm, dist_eq_norm, ← sub_add_sub_cancel x y z]
    exact hu _ _
  have : CompleteSpace K := (total_iff K).mp ht
  obtain ⟨x,hx,h⟩ := hn
  let : NontriviallyNormedField K := ⟨⟨⟨x,hx⟩,h⟩⟩
  let : NormedAlgebra K L :=
    { (inferInstance : Algebra K L) with
      norm_smul_le := fun _ _ => (norm_mul _ _).le }
  constructor
  · intro _ g y
    change ‖g y‖ = ‖y‖
    simpa only [NormedAlgebra.norm_eq_spectralNorm K] using (spectralNorm_eq_of_equiv g y).symm
  · intro F _
    exact (total_iff F.toSubfield).mpr (FiniteDimensional.complete K F)
