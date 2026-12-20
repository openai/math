module
public import OAI.NumberTheory.ShaFiniteness.Section.Balance
import OAI.NumberTheory.RankCircuits.EC.Sampling

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open Real

variable {ι : Type*} [Fintype ι]
  {E : Geo} {m d : ℕ} {f : Pt → ℂ} {R : ι → Pt}

lemma SplitS.sum_height_le (h : SplitS E m d f R)
    (ha : Covariant (fun g => E.auto g) alg f)
    {B : World → ℝ} (hB : WFinite B)
    (hb : ∀ w P, feeS E m d w f P ≤ exp (B w)) :
    ∑ i, height E (R i) ≤ asum B := by
  obtain ⟨C,hC,hs,hf⟩ := h.balance ha
  let L := fun w => 2 * log (E.slack w) + winf (log (Fintype.card ι + 1)) w
  have hL : WFinite L := ((WFinite.log_slack E).const_mul 2).add (.winf _)
  have eL (w) : exp (L w) = E.slack w ^ 2 * w.loss (Fintype.card ι + 1) := by
    dsimp only [L]
    rw [exp_add,two_mul,exp_add,exp_log (by mist only),←sq]
    congr 1
    cases w
    · exact exp_log (by positivity)
    · exact exp_zero
  have amp (k : ℕ) [NeZero k] :
      (k : ℝ)^2 * asum C ≤ k^2 * asum B + Fintype.card ι * asum L := by
    obtain ⟨D,hD,hsD,hd⟩ := delta_distribution E k
    have ampw (w) :
        (k : ℝ)^2 * C w ≤ k^2 * B w + Fintype.card ι * (L w + D w) := by
      obtain ⟨X,hX⟩ := E.avoid_points w (fun i => k • R i)
      let P := DivisibleBy.div X k
      have hδ (i) :
          exp (-(L w + D w)) ≤ ∏ t : Grid k, E.delta w (P - t.val - R i) := by
        have hp : k • P = X := DivisibleBy.div_cancel X (NeZero.ne _)
        have lo := hX i
        rw [← hp, ← smul_sub, hd, ← eL] at lo
        rw [show (fun t : Grid k => E.delta w (P - t.val - R i)) =
            (fun t => E.delta w (P - R i - t.val)) from
          funext fun t => congrArg _ (by abel)]
        mist only [lo]
      have hprod :
          (∏ _t : Grid k, exp (C w)) * ∏ _i : ι, exp (-(L w + D w)) ≤
            ∏ _t : Grid k, exp (B w) := by
        refine (mul_le_mul_of_nonneg_left
          (Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) (fun i _ => hδ i))
          (Finset.prod_nonneg (fun _ _ => (exp_pos _).le))).trans ?_
        rw [Finset.prod_comm (f := fun i (t : Grid k) => E.delta w (P-t.val-R i)),
          ← Finset.prod_mul_distrib]
        simp_rw [← hf]
        exact Finset.prod_le_prod₀ (fun _ _ => feeS_nonneg ..) (fun _ _ => hb ..)
      simp only [← exp_sum, ← exp_add, exp_le_exp, Finset.sum_const, Finset.card_univ,
        Grid.card,nsmul_eq_mul,Nat.cast_pow] at hprod
      linarith
    have a := asum_mono (hC.const_mul _) ((hB.const_mul _).add ((hL.add hD).const_mul _)) ampw
    rwa [asum_add,asum_const_mul,asum_const_mul,asum_const_mul,asum_add,hsD,add_zero] at a
  rw [← hs]
  by_contra! hn
  obtain ⟨n,hn'⟩ := exists_nat_gt ((Fintype.card ι * asum L) / (asum C - asum B))
  have he : (n : ℝ) ≤ ((n+1:ℕ):ℝ)^2 := by push_cast; nlinarith
  have := (div_lt_iff₀ (sub_pos.mpr hn)).mp (hn'.trans_le he)
  linarith [amp (n+1)]

lemma SplitS.sum_height_le_arch (h : SplitS E m d f R)
    {K : Amb} [NumberField K] (hK : Covariant (fun g => E.auto g) K f)
    {H : ℝ}
    (hfin : ∀ (p : Nat.Primes) (e : Pad p) P, feeS E m d (.fin e) f P ≤ 1)
    (hinf : ∀ g P, feeS E m d (.inf g) f P ≤ exp H) :
    ∑ i, height E (R i) ≤ H := by
  rw [← asum_winf H]
  refine h.sum_height_le (fun g hg => hK g (hg.mono (le_alg K))) (.winf _) ?_
  rintro (g|e) P
  · exact hinf g P
  · exact (hfin _ e P).trans_eq exp_zero.symm

end OAI.NumberTheory.ShaFiniteness
