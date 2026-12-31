module

public import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Loom
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.LoudSong
import OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap.Drops

/-!
# Detection by comparing two tuple sums
-/

set_option linter.unusedSectionVars false

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling

open AlgebraicGeometry.Langlands.Affinoid

namespace Cap
open Silk

variable {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K] {r : ℕ}


private lemma slack {n r q S j N C D H : ℝ}
    (hn : r < n) (hq : 0 < q) (hS : 0 < S) (hH : 0 < H)
    (hc : 0 < C) (hD : (q+1)*C < D)
    (rate : S * (q+1) < (n-r)*j*N) :
    ∃ a b : ℝ, 0 < a ∧
      a - b * (n-r) * H ≤ S * -H ∧ a + b * (q * D) ≤ N * (j * (D-C)) := by
  have cd : C < D := by nlinarith
  have r0 : 0 < n-r := by linarith
  have qD : 0 < q*D := mul_pos hq (hc.trans cd)
  have lt : S / (n-r) < N * (j * (D-C)) / (q*D) := by
    rw [div_lt_div_iff₀ r0 qD]
    have := mul_lt_mul_of_pos_right rate (sub_pos.mpr cd)
    linarith [mul_lt_mul_of_pos_left hD hS]
  obtain ⟨b,b1,b2⟩ := exists_between lt
  rw [div_lt_iff₀ r0] at b1
  rw [lt_div_iff₀ qD] at b2
  let x := (b * (n-r) - S) * H
  let y := N * (j * (D-C)) - b * (q*D)
  refine ⟨min x y,b,lt_min (mul_pos (by linarith) hH) (sub_pos.mpr b2), ?_, ?_⟩
  · linarith [show min x y ≤ (b*(n-r)-S)*H from min_le_left x y]
  · exact le_sub_iff_add_le.mp (min_le_right x y)

private lemma tally {ι : Type} [Fintype ι] {u : ι → ℝ} {m : ℕ} (P : ι → Prop)
    (h : m ≤ Nat.card {i // P i}) (nonneg : ∀ i, 0 ≤ u i) {b : ℝ}
    (hb : 0 ≤ b) (high : ∀ i, P i → b ≤ u i) :
    m * b ≤ ∑ i, u i := by
  classical
  refine (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr h) hb).trans ?_
  rw [Nat.card_eq_fintype_card,Fintype.card_subtype]
  let p := Finset.univ.filter P
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  apply le_trans (b := ∑ i ∈ p, u i)
  · exact Finset.sum_le_sum fun i hi => high i (Finset.mem_filter.mp hi).2
  · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ => nonneg i

private lemma width (x n : ℝ) (hx : 0 < x) (hn : 0 < n) :
    ∃ H : ℝ, 0 < H ∧ n * (H + H) < x ∧ vg K (-H) := by
  have t : 1 < Real.exp (x / (n+n)) := Real.one_lt_exp_iff.mpr (by positivity)
  obtain ⟨a,ha,ha'⟩ := BLine.exists_norm_between K zero_le_one t
  have p := zero_lt_one.trans ha
  refine ⟨Real.log ‖a‖, Real.log_pos ha, ?_, a, by rw [neg_neg,Real.exp_log p]⟩
  rw [← Real.log_lt_iff_lt_exp p, lt_div_iff₀ (by positivity)] at ha'
  linarith

theorem detection : Detection K := by
  intro r q p d ω s C D j ε I f hr hq hd hw hs hj hc hD vD L B
  have q0 : 0 < (q:ℝ) := by exact_mod_cast hq
  have cd : C < D := by nlinarith
  obtain ⟨F,ps,len,heavy⟩ := heavy B hr hq hd L cd hD vD
  have rn : (r:ℝ) < B.n := by exact_mod_cast F.size
  have np : 0 < (B.n:ℝ) := by exact_mod_cast F.pos
  obtain ⟨H,hH,width,vH⟩ := width (K := K) _ _ hw np
  let S := (B.n:ℝ)^r * s
  let M := (B.N:ℝ)*d*q^r
  have rate : S * (q+1) < ((B.n:ℝ)-r)*j*M := by
    dsimp [S]
    rw [mul_assoc,mul_comm ((B.n:ℝ)^r)]
    exact B.rate
  obtain ⟨a,b,ha,outer,inner⟩ := slack rn q0 (by positivity) hH hc hD rate
  have vol : 0 < (B.n:ℝ)^r := by positivity
  obtain ⟨δ,hδ,lt⟩ := exists_between (div_pos ha vol)
  rw [lt_div_iff₀ vol, mul_comm] at lt
  refine ⟨ps, by rw [len]; exact B.count, δ,hδ, fun v h x hx lx => ?_⟩
  by_contra! miss
  obtain ⟨y,w,dy,rhyme,lw⟩ := h.soft_song hw F hx lx Finset.univ
  simp only [Finset.card_univ,Fintype.card_fin,Nat.cast_pow] at lw
  have qD := (mul_pos q0 (hc.trans cd)).le
  refine lt.not_ge ((h.loud_song (d := b) hH width vH qD ?_ ?_ ?_ rhyme dy).trans lw)
  · obtain ⟨c,e⟩ := vD
    exact ⟨c^q, by rw [norm_pow,e, ← Real.exp_nat_mul,mul_neg]⟩
  · rwa [← mul_assoc ((B.n:ℝ)^r)]
  intro y w rhyme ey
  have dy (i) := (ey i).le
  have spin (i) : Spin (w i) :=
    (rhyme.shows i).spin fun l => (dy l).trans (by simpa)
  have nn (i) : 0 ≤ v (w i) := by
    simpa using h.slope _ (around_of_spin hw (spin i)) 0 le_rfl
      (fun l => by simp [heights, spin i l])
  apply inner.trans
  unfold M
  rw [← len, ← Nat.cast_pow, ← Nat.cast_mul, ← Nat.cast_mul]
  apply tally _ (heavy rhyme dy) nn (mul_nonneg hj.le (sub_nonneg.mpr cd.le))
  rintro i ⟨k,hk,z,e,bound⟩
  rw [← e]
  exact miss k hk z bound

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.Cap
