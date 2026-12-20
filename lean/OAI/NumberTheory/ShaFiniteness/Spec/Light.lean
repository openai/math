module

public import OAI.NumberTheory.ShaFiniteness.Spec.Term
import OAI.NumberTheory.ShaFiniteness.Pad.Global

/-!
# Paying for involvement
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Spec

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Real
open scoped BigOperators

variable {E : Geo} {u : Param} {K L : Amb}
  [NumberField K] [IsGalois ℚ K] [NumberField L]
  {B : Arena E u K} {q : Nat.Primes}

attribute [local instance] pads

lemma sum_diffLog_le (s : Finset Nat.Primes) :
    ∑ q ∈ s, diffLog L q ≤ rdLog L := by
  classical
  obtain ⟨t,ht⟩ := out_finset (cofinite_unram L)
  rw [rdLog_sum (s ∪ t) (fun q h => ht q (fun hq => h (Finset.mem_union_right _ hq)))]
  exact Finset.sum_le_sum_of_subset_of_nonneg Finset.subset_union_left
    (fun _ _ _ => diffLog_nonneg ..)

/-- A varying term pays, since its own local different is nonzero. -/
lemma Term.Over.pay {t : Term E} (h : t.Over L) (r : Ready B L) (hq : B.Hot q)
    {σ τ : Gal(K/ℚ)} (e : Pad q)
    (hi : IsInertia (padRes K e) (σ * τ⁻¹)) (hne : t.z σ ≠ t.z τ) :
    diffLog K q ≤ u.P ^ 111 * localDiff L e := by
  obtain ⟨g,hg,nf⟩ := h.movement r.le e hi hne
  have hn : ¬Unram L q := fun hu => nf (Pads.unram_iff_inertia.mp hu e g hg)
  have lb : log q.val / 2 ≤ localDiff L e :=
    Ram.diff_lb ⟨Ram.mk L ⟨g,hg⟩, fun he => nf (Ram.mk_eq_one.mp he)⟩
  apply (r.protect q hq hn).2.trans
  money only [lb,q.property.two_le]

lemma light (t : u.Index → Term E)
    {ι : Type} [Finite ι] (L : ι → Amb) [∀ i, NumberField (L i)]
    (small : Nat.card ι ≤ u.d+1)
    (r : ∀ i, Ready B (L i))
    (h : ∀ j, ∃ i, (t j).Over (L i)) :
    B.Light (fun j => (t j).z) := by
  classical
  intro s hs
  let := Fintype.ofFinite ι
  refine le_trans (b := ∑ q ∈ s, u.P ^ 111 * ∑ i, diffLog (L i) q) ?_ ?_
  · apply Finset.sum_le_sum
    intro q hq
    conv_rhs =>
      arg 2
      arg 2
      ext i
      rw [Ram.diffLog_avg_up _ (IntermediateField.inclusion (r i).le).toRingHom]
    rw [← Finset.expect_sum_comm, Finset.mul_expect, Finset.mul_expect]
    refine Finset.expect_le_expect fun w _ => ?_
    obtain ⟨e,rfl⟩ := padRes_surjective K q w
    change _ ≤ u.P ^ 111 * ∑ i, localDiff (L i) e
    have hP := pow_nonneg u.P_pos.le 111
    split
    · next hex =>
        rw [mul_one]
        obtain ⟨j,σ,τ,hi,hne⟩ := hex
        obtain ⟨i,hh⟩ := h j
        exact (hh.pay (r i) (hs q hq) e hi hne).trans (mul_le_mul_of_nonneg_left
          (Finset.single_le_sum (fun i _ => Ram.diff_nonneg (L i) e) (Finset.mem_univ i)) hP)
    · rw [mul_zero]
      exact mul_nonneg hP (Finset.sum_nonneg (fun _ _ => Ram.diff_nonneg _ _))
  · rw [← Finset.mul_sum, Finset.sum_comm]
    refine le_trans (mul_le_mul_of_nonneg_left
      (Finset.sum_le_sum (fun i _ => (sum_diffLog_le _).trans (r i).disc))
      (pow_nonneg u.P_pos.le _)) ?_
    rw [Finset.sum_const, nsmul_eq_mul, Finset.card_univ, ← Nat.card_eq_fintype_card]
    money only [small]

end OAI.NumberTheory.ShaFiniteness.Spec
