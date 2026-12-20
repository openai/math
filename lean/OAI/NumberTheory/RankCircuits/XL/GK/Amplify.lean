module

public import OAI.NumberTheory.RankCircuits.XL.GK.Separation
public import OAI.NumberTheory.RankCircuits.XL.GK.Reading
public import OAI.NumberTheory.RankCircuits.XL.GK.Backlight

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.XL.GK
open Nat (Primes)

open Analytic Analytic.FieldChart
open scoped LaurentSeries PowerSeries
open PowerSeries hiding X

structure Lamp (L : Subfield ℂ) (N : ℕ) [NeZero N] (D : ℂ⟦X⟧) : Prop where
  ne : D ≠ 0
  zero : constantCoeff D = 0
  ink_mem : D ∈ ink L.toSubring
  integral : ∀ i, IsIntegral ℤ (coeff i D)
  expands : ∃ x, qxp x = puff N D
  glow (σ) : Glow N (tint σ D) ((N:ℝ)^6)

def Seen (L : Subfield ℂ) (N : ℕ) [NeZero N] {p : Primes} (w : V p) : Prop :=
  ∃ G, Fine L N w G ∧ ∀ σ, ∃ A, Glow N (tint σ G) A

section
variable {ι : Type*} [Fintype ι] {k : ℕ}

private def band (B : ι × Fin k → ℂ⟦X⟧) (r : ι × Fin k → Fin (2^k)) : ℂ⟦X⟧ :=
  ∑ i, (r i).val * B i

private lemma band_sub (B : ι × Fin k → ℂ⟦X⟧) (r s : ι × Fin k → Fin (2^k)) :
    band B r - band B s =
    ∑ i, (((r i).val:ℤ)-(s i).val:ℤ) * B i := by
  simp only [band,Int.cast_sub,Int.cast_natCast,sub_mul,Finset.sum_sub_distrib]

private def fly (D : ℂ⟦X⟧) (G : ι → ℂ⟦X⟧) (i : ι × Fin k) := D^i.2.val * G i.1

variable {N : ℕ} {D : ℂ⟦X⟧} {G : ι → ℂ⟦X⟧}

private lemma band_ink (R : Subring ℂ) (u : ℂ)
    (hD : rescale u D ∈ ink R) (hG : ∀ i, rescale u (G i) ∈ ink R)
    (r : ι × Fin k → Fin (2^k)) :
    rescale u (band (fly D G) r) ∈ ink R := by
  simp only [band,fly,map_sum,map_mul,map_natCast,map_pow]
  exact sum_mem (fun _ _ => mul_mem (natCast_mem ..) (mul_mem (pow_mem hD _) (hG _)))

private lemma band_glow (hn : (10:ℝ) ≤ N) (hk : Fintype.card ι ≤ k)
    (σ : Gal(ℂ/ℚ)) (hD : Glow N (tint σ D) ((N:ℝ)^6))
    (hG : ∀ i, Glow N (tint σ (G i)) k)
    (r s : ι × Fin k → Fin (2^k)) :
    Glow N (tint σ (band (fly D G) r - band (fly D G) s)) (k*(N:ℝ)^7) := by
  rw [band_sub,map_sum]
  refine (Glow.sum (B:=(k:ℝ)+k) (A:=k+(k*(N:ℝ)^6+k)) ?_ ?_).mono ?_
  · intro i
    rw [fly,map_mul,map_mul,map_pow,map_intCast]
    apply (Glow.intCast _).mul
    · exact ((hD.pow _).mono (by gcongr; exact i.2.isLt.le)).mul (hG _)
    · have b : |((r i).val:ℤ)-(s i).val| ≤ ((2^k:ℕ):ℤ) := by rw [abs_le]; omega
      refine le_trans (show _ ≤ (2:ℝ)^k by exact_mod_cast b) ?_
      rw [← mul_one (k:ℝ),Real.exp_nat_mul]
      gcongr
      linarith [Real.add_one_le_exp 1]
  · rw [Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Real.exp_add]
    have : (k:ℝ) ≤ Real.exp k := by linarith [Real.add_one_le_exp k]
    gcongr
    exact le_trans (by exact_mod_cast hk) this
  · have : (N:ℝ)^6 + 4 ≤ (N:ℝ)^7 := by
      have := one_le_pow₀ (by linarith : (1:ℝ) ≤ N) (n:=6)
      nlinarith
    apply le_trans _ (mul_le_mul_of_nonneg_left this (by positivity))
    exact le_of_eq (by ring)
end

open Filter

/-- Any distinct classes unseen locally to high order, with Galois-bounded and
archimedean realizations. Conclusion polynomial *cardinality*. -/
lemma amplified [Canvas] {N : ℕ} [NeZero N] {p : Primes}
    (hn : 10 ≤ N) (hp : p.val ≤ N)
    {L : Subfield ℂ} [NumberField L] (hl : HasRoots L N)
    (d : ∃ D, Lamp L N D)
    {ι : Type*} [Finite ι] (w : ι → V p) (hw : Function.Injective w)
    (h : ∀ i, Seen L N (w i))
    (hz : ∀ i, Hidden N (N^10) (w i)) :
    Nat.card ι ≤ 2 * N^29 * dim L := by
  cases nonempty_fintype ι
  obtain ⟨D,hD⟩ := d
  choose G hG hm using h
  have hv : ∀ᶠ k : ℕ in atTop, ∀ i σ, Glow N (tint σ (G i)) k := by
    refine eventually_all.mpr fun i => uniform_tint
      (P:=fun (k : ℕ) g => Glow N g k) (L:=L) (mem_ink.mp (hG i).ink_mem) fun σ => ?_
    obtain ⟨A,hA⟩ := hm i σ
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop A)] with k hk
    exact hA.mono hk
  obtain ⟨k,gl,kc,kp⟩ := (hv.and ((eventually_ge_atTop (Fintype.card ι)).and
    (eventually_gt_atTop 0))).exists
  have np : 0 < N ^ 10 := NeZero.pos _
  obtain ⟨u,hu⟩ := IsAlgClosed.exists_pow_nat_eq ((p.val:ℂ)^2) np
  obtain ⟨E,hE,hle,hue,ed⟩ := adjoin_root L np.ne' (x:=u)
    (by rw [hu]; exact pow_mem (natCast_mem ..) _)
  have hi : IsIntegral ℤ u := IsIntegral.of_pow np
    (by rw [hu]; exact (isIntegral_natCast _).pow _)
  have nr : (10:ℝ) ≤ N := by exact_mod_cast hn
  have b := bright_rows nr (A:=k*N^7) (mul_pos kp (NeZero.pos _)) (dimmer_of nr hp hu)
    (band (k:=k) (fly D G)) (by
      intro r s e
      rw [← sub_eq_zero,band_sub] at e
      funext i
      have z := separate_columns w hw G (fun i => (hG i).mark)
        hD.ne hD.zero hD.expands k _ e i
      exact Fin.ext (by exact_mod_cast sub_eq_zero.mp z))
    E
    (fun r => mem_ink.mp (band_ink E.toSubring u
      (ink_rescale hue (ink_mono hle hD.ink_mem))
      (fun i => ink_rescale hue (ink_mono hle (hG i).ink_mem)) r))
    (fun r => mem_ink.mp (band_ink (integralClosure ℤ ℂ).toSubring u
      (ink_rescale hi (mem_ink.mpr hD.integral))
      (fun i => mem_ink.mpr ((hG i).integral_scaled (by omega) hl np (hz i) hu)) r))
    (fun r s σ => by
      rw [Nat.cast_mul,Nat.cast_pow]
      exact band_glow nr kc σ (hD.glow σ) (fun i => gl i σ) r s)
  rw [Nat.card_fun,Nat.card_prod,Nat.card_fin,Nat.card_fin,
    ← pow_mul,pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)] at b
  apply le_of_mul_le_mul_left _ (pow_pos kp 2)
  calc
    _ = k * (Nat.card ι * k) := by ring
    _ ≤ 2 * (k * N ^ 7) * (dim L * N ^ 10) * (k * N ^ 7 * N ^ 5) := by
        refine b.trans ?_
        gcongr
    _ = _ := by ring

end OAI.NumberTheory.RankCircuits.XL.GK
