module

public import OAI.NumberTheory.Transcendence.Tensor.Robust.Twirl
public import OAI.NumberTheory.Transcendence.Tensor.Robust.TwirlSpec
import OAI.NumberTheory.Transcendence.Tensor.Robust.Final

/-! # Robust pricing around noisy targets

Convert a constant-error approximation into an exponentially
good one in powers via signed permutations and sparse averaging.
The same operation upgrades any alleged modular approximation,
provided (as in our application) we are allowed an initial
scaling. We take the real part to work with ordinary integers.

See `Twirl` for background and references.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Tensor.Robust

open scoped Classical BigOperators ComplexConjugate
open Filter

variable {X : Type} [Fintype X]

section Sample

variable {S : Type} [Fintype S] [Nonempty S]
  {f : S → X → ℂ} {m : X → ℂ}

theorem energy_translate (hm : ∀ x, 𝔼 s, f s x = m x) (U : X → ℂ) :
    𝔼 s, energy (f s + U) =
      energy (m + U) + (𝔼 s, energy (f s)) - energy m := by
  simp only [energy, Finset.expect_sum_comm, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  simp only [Pi.add_apply, Complex.sq_norm, Complex.normSq_add, Finset.expect_add_distrib,
    Fintype.expect_const, ← Finset.mul_expect, ← Complex.re_expect, ← Finset.expect_mul, hm]
  ring

theorem energy_expect_le (hm : ∀ x, 𝔼 s, f s x = m x) :
    energy m ≤ 𝔼 s, energy (f s) := by
  rw [← sub_nonneg, ← zero_add (𝔼 s, energy (f s))]
  nth_rw 2 [show 0 = energy (m + -m) by simp [energy]]
  rw [← energy_translate hm]
  exact Finset.expect_nonneg (fun (_ : S) _ => energy_nonneg _)

/-- Mean-square approximation to the mean, in unnormalized form. -/
theorem exists_sample (hm : ∀ x, 𝔼 s, f s x = m x) (k : ℕ) :
    ∃ v : Fin k → S,
      energy ((∑ i, f (v i)) - k • m) ≤ k * 𝔼 s, energy (f s) := by
  induction k with
  | zero => exact ⟨Fin.elim0, by simp [energy]⟩
  | succ k ih =>
    obtain ⟨v, hv⟩ := ih
    let U := (∑ i, f (v i)) - k • m - m
    have hs : 𝔼 s, energy (f s + U) ≤ ((k+1 : ℕ) : ℝ) * 𝔼 s, energy (f s) := by
      rw [energy_translate hm, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      simp only [U, add_sub_cancel]
      linarith only [hv, energy_nonneg m]
    obtain ⟨s, _, hs⟩ := Finset.exists_le_of_expect_le Finset.univ_nonempty hs
    refine ⟨Fin.cons s v, ?_⟩
    rw [Fin.sum_univ_succ, add_smul, one_smul]
    simpa [U, ← sub_sub, add_sub_assoc] using hs

end Sample

/-! ## Scaling a noisy target

Take the n-th power, normalizing by its (large enough) projection
coefficient and also scaling down by the sample count. Use the real
part, which doesn't hurt the error bound.
-/

def realPart (T : X → ℂ) : X → ℂ := fun x => (T x).re

theorem energy_realPart (T : X → ℂ) : energy (realPart T) ≤ energy T :=
  Finset.sum_le_sum fun x _ => by
    rw [realPart, Complex.norm_real]
    exact pow_le_pow_left₀ (norm_nonneg _) (Complex.abs_re_le_norm _) _

namespace Twirl

variable [AddCommGroup X] (H : AddSubgroup X)
  {U Y : X → ℂ}

theorem coeff_target (hind : Y = fun x => ind (x ∈ H)) : coeff H Y = 1 := by
  simp [coeff, hind, ind]

theorem coeff_sub (T U : X → ℂ) : coeff H (T-U) = coeff H T - coeff H U :=
  Finset.expect_sub_distrib ..

theorem coeff_realPart (T : X → ℂ) :
    coeff H (realPart T) = (coeff H T).re := by
  simp [coeff, realPart, Complex.re_expect, Complex.ofReal_expect]

theorem coeff_smul (c : ℂ) (T : X → ℂ) :
    coeff H (c • T) = c * coeff H T :=
  (Finset.mul_expect ..).symm

theorem coeff_pow (T : X → ℂ) (n : ℕ) :
    coeff (many H (Fin n)) (tpow T n) = (coeff H T)^n := by
  unfold coeff
  rw [Finset.expect_eq_sum_div_card, Finset.expect_eq_sum_div_card]
  rw [Finset.card_univ, many_card, Fintype.card_fin, Nat.cast_pow, Finset.card_univ, div_pow]
  congr 1
  let f := fun (_ : Fin n) (x : H) => T x
  have e : (∑ x : many H (Fin n), tpow T n x.val) = ∏ i, ∑ x, f i x := by
    rw [Fintype.prod_sum f]
    exact Fintype.sum_equiv (manyEquiv ..) _ _ (fun _ => rfl)
  simpa [f] using e

theorem one_le_energy (hind : Y = fun x => ind (x ∈ H)) :
    1 ≤ energy Y := by
  rw [hind, energy_ind]
  exact_mod_cast Fintype.card_pos (α := H)

theorem energy_projection (hind : Y = fun x => ind (x ∈ H)) (T : X → ℂ) :
    ‖coeff H T‖ ^ 2 * energy Y ≤ energy T := by
  have hm (x : X) :
      𝔼 s : Seed H, run H s T x = (coeff H T • Y) x := by
    rw [hind, expect_run]; rfl
  simpa only [energy_smul, energy_run, Fintype.expect_const] using energy_expect_le hm

theorem coeff_lower (hind : Y = fun x => ind (x ∈ H))
    (herr : 4 * energy (U - Y) ≤ energy Y) : 1/2 ≤ ‖coeff H U‖ := by
  have hy : 0 < energy Y := zero_lt_one.trans_le (one_le_energy H hind)
  have hp := energy_projection H hind (U - Y)
  rw [coeff_sub, coeff_target H hind] at hp
  have hd : ‖coeff H U - 1‖ ≤ 1/2 := by
    apply le_of_sq_le_sq _ (by norm_num)
    apply (mul_le_mul_iff_left₀ hy).mp
    linarith only [hp, herr]
  linarith [norm_sub_norm_le (1 : ℂ) (coeff H U), norm_sub_rev (1 : ℂ) (coeff H U),
    norm_one (α := ℂ)]

/-- A rough energy bound after normalization. -/
theorem energy_normalized (hind : Y = fun x => ind (x ∈ H))
    (herr : 4 * energy (U - Y) ≤ energy Y) :
    ‖coeff H U‖⁻¹ ^ 2 * energy U ≤ 16 * energy Y := by
  have hi : ‖coeff H U‖⁻¹ ≤ 2 := by
    simpa using one_div_le_one_div_of_le (by norm_num) (coeff_lower H hind herr)
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hi 2) (energy_nonneg U)).trans
  have ha := energy_add (U - Y) Y
  rw [sub_add_cancel] at ha
  linarith only [ha, herr, energy_nonneg Y]

def samples (n : ℕ) : ℕ := 2^(10*n)

theorem samples_pos (n : ℕ) : 0 < samples n := pow_pos (by decide) _

structure Scaled (V Y : X → ℂ) (n : ℕ) : Prop where
  mass : (samples n : ℂ) * coeff H V = 1
  bound : samples n * energy V ≤ ((2 : ℝ)^(6*n))⁻¹ * energy Y

theorem exists_scale (hind : Y = fun x => ind (x ∈ H))
    (herr : 4 * energy (U - Y) ≤ energy Y) (n : ℕ) :
    ∃ c : ℂ, Scaled (many H (Fin n)) (realPart (c • tpow U n)) (tpow Y n) n := by
  have hk : 0 < (samples n : ℝ) := by exact_mod_cast samples_pos n
  have hp : 0 < ‖coeff H U‖ := (by norm_num : (0 : ℝ) < 1/2).trans_le
    (coeff_lower H hind herr)
  refine ⟨(samples n : ℂ)⁻¹ * (coeff H U)⁻¹ ^ n, ?_, ?_⟩
  · rw [coeff_realPart, coeff_smul, coeff_pow, mul_assoc, ← mul_pow,
      inv_mul_cancel₀ (norm_pos_iff.mp hp), one_pow, mul_one]
    rw [← Complex.ofReal_natCast, ← Complex.ofReal_inv, Complex.ofReal_re,
      ← Complex.ofReal_mul, mul_inv_cancel₀ hk.ne', Complex.ofReal_one]
  · apply (mul_le_mul_of_nonneg_left (energy_realPart _) hk.le).trans
    rw [energy_smul, norm_mul, norm_inv, Complex.norm_natCast, norm_pow, norm_inv,
      energy_pow, energy_pow]
    calc
      _ = (samples n : ℝ)⁻¹ * (‖coeff H U‖⁻¹ ^ 2 * energy U)^n := by
        rw [mul_pow, mul_pow _ _ n, pow_right_comm _ 2 n]
        field_simp
      _ ≤ (samples n : ℝ)⁻¹ * (16 * energy Y)^n := by
        gcongr 2
        · exact mul_nonneg (sq_nonneg _) (energy_nonneg _)
        · exact energy_normalized H hind herr
      _ = _ := by
        simp only [samples, pow_mul, Nat.cast_pow, Nat.cast_ofNat, ← inv_pow, ← mul_pow]
        congr 1
        ring

/-- Sparse twirl sum close to the target. -/
theorem Scaled.sparse (hind : Y = fun x => ind (x ∈ H))
    {V : X → ℂ} {n : ℕ} (h : Scaled H V Y n) :
    ∃ v : Fin (samples n) → Seed H,
      energy ((∑ i, run H (v i) V) - Y) ≤ ((2 : ℝ)^(6*n))⁻¹ * energy Y := by
  have hm (x : X) :
      𝔼 s : Seed H, run H s V x = (coeff H V • Y) x := by
    rw [hind, expect_run]; rfl
  obtain ⟨v, he⟩ := exists_sample hm (samples n)
  simp only [energy_run, Fintype.expect_const] at he
  rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul, h.mass, one_smul] at he
  exact ⟨v, he.trans h.bound⟩

/-! ## Transport modular approximations through twirling -/

def packet {n : ℕ} (v : Fin (samples n) → Seed H) :
    (X → ℂ) →ₗ[ℂ] (X → ℂ) :=
  ∑ i, run H (v i)

omit [Fintype X] in
theorem packet_apply {n : ℕ} (v : Fin (samples n) → Seed H) (T : X → ℂ) (x : X) :
    packet H v T x = ∑ i, run H (v i) T x := by
  rw [packet, LinearMap.sum_apply, Finset.sum_apply]

variable {n : ℕ} (v : Fin (samples n) → Seed H)

theorem packet_energy (T : X → ℂ) :
    energy (packet H v T) ≤ ((samples n : ℝ) * ∑ x, ‖T x‖)^2 := by
  have he : (∑ x, ‖packet H v T x‖) ≤ (samples n : ℝ) * ∑ x, ‖T x‖ := by
    simp_rw [packet_apply]
    apply (Finset.sum_le_sum (fun _ _ => norm_sum_le ..)).trans
    rw [Finset.sum_comm]
    simp only [run_apply, norm_mul, AddChar.norm_apply, mul_one]
    conv_rhs =>
      rw [← nsmul_eq_mul, ← Fintype.card_fin (samples n), ← Finset.card_univ, ← Finset.sum_const]
    exact le_of_eq <| Finset.sum_congr rfl fun i _ =>
      Equiv.sum_comp (Equiv.addRight (v i).1.val) (fun x => ‖T x‖)
  refine le_trans ?_ (pow_le_pow_left₀ (by positivity) he 2)
  rw [sq, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro x hx
  rw [sq]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum (fun _ _ => norm_nonneg _) hx)
    (norm_nonneg _)

theorem packet_approx (hind : Y = fun x => ind (x ∈ H))
    (hn : 0 < n)
    {V : X → ℂ} (h : Scaled H V Y n)
    {Z D : X → ℂ} (he : ∑ x, ‖V x - Z x - D x‖ ≤ ((2 : ℝ)^(20*n))⁻¹) :
    ∃ v : Fin (samples n) → Seed H,
      energy (Y - packet H v Z - packet H v D) ≤ (((2 : ℝ)^n)⁻¹)^2 * energy Y := by
  obtain ⟨v, hv⟩ := h.sparse H hind
  refine ⟨v, ?_⟩
  rw [← LinearMap.sum_apply] at hv
  change energy (packet H v V - Y) ≤ _ at hv
  have hd : energy (packet H v (V-Z-D)) ≤ ((2 : ℝ)^(6*n))⁻¹ * energy Y := by
    apply (packet_energy ..).trans
    apply (pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left he (by positivity)) 2).trans
    apply le_trans _ (le_mul_of_one_le_right (by positivity) (one_le_energy H hind))
    rw [samples, Nat.cast_pow, Nat.cast_ofNat]
    simp only [pow_mul, ← inv_pow, ← mul_pow]
    rw [pow_right_comm _ n 2]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) _
  rw [show Y - packet H v Z - packet H v D =
        packet H v (V-Z-D) - (packet H v V - Y) by rw [map_sub, map_sub]; abel]
  apply (energy_sub ..).trans
  apply (mul_le_mul_of_nonneg_left (add_le_add hd hv) (by norm_num)).trans
  rw [← two_mul, ← mul_assoc, ← mul_assoc]
  apply mul_le_mul_of_nonneg_right _ (energy_nonneg _)
  calc
    _ ≤ (2*2 : ℝ)^n * (2^(6*n))⁻¹ :=
      mul_le_mul_of_nonneg_right (le_self_pow₀ (by norm_num) hn.ne') (by positivity)
    _ ≤ _ := by
      rw [pow_mul, ← inv_pow, ← mul_pow, ← inv_pow (2:ℝ) n, pow_right_comm _ n 2]
      exact pow_le_pow_left₀ (by positivity) (by norm_num) _

omit [Fintype X] in
theorem packet_divisible {L : Layout Plane X} (hb : Binary L)
    {T : X → ℂ} {d : ℤ} (h : ∀ x, DivBy (T x) d) (x : X) :
    DivBy (packet H v T x) d := by
  rw [packet_apply]
  exact DivBy.sum fun _ _ => divisible H hb _ h _

/-- Transportation costs sampling entropy times width. -/
theorem packet_tp {L : Layout Plane X} (hb : Binary L)
    (hw : Width L.supp 100) {T : X → ℂ} {p : ℝ} (h : TP L T (p * n)) :
    TP L (packet H v T) ((p + 1000) * n) := by
  refine ((TP.sum hw (fun i => tp H hb (v i) h)).congr
    (fun x => (packet_apply H v T x).symm)).mono ?_
  rw [bits_eq, Fintype.card_fin, samples, Nat.cast_pow, Nat.cast_ofNat,
    Real.logb_pow, Real.logb_self_eq_one (by norm_num)]
  push_cast
  exact le_of_eq (by ring)

end Twirl

/-! ## Application to books -/

theorem Noisy.isBinary {b : Book} {U : b.Index → ℂ} (h : Noisy b U) :
    Binary b.layout where
  double x := funext fun i =>
    Prod.ext (h.binary i _) (Prod.ext (h.binary i _) (h.binary i _))
  translate x s y z e i := by
    simpa [Label.layout, Layout.triple, Layout.wire] using e i

private theorem book_ind (b : Book) (h : IsTarget b.layout b.tensor b.cost) :
    b.tensor = fun x => ind (x ∈ b.diag) := by
  funext x
  rcases h.zero_or_one x with e | e <;> simp [b.mem_diag, e]

/-- Noisy mesh robustness. -/
theorem NoisyPrice.assemblyStep [BlockObstruction] : NoisyPrice := by
  constructor
  intro b U hU u v g h hg hh hgap
  have hb := hU.isBinary
  have ht : IsTarget b.layout b.tensor b.cost :=
    IsTarget.pi (fun _ => .triple ..)
  have hi := book_ind b ht
  -- Still enough gap after sampling cost.
  have hgap' : u * (h + 1000) < v * (g - 1000) := by
    have a : (h + 1000) ≤ 2 * h := by linarith only [hg, hh]
    have d : g ≤ 2 * (g - 1000) := by linarith only [hg]
    have nn : 0 ≤ (u : ℝ) * h := mul_nonneg (by positivity) (by linarith only [hg, hh])
    linarith only [hgap, nn, mul_le_mul_of_nonneg_left a (Nat.cast_nonneg u),
      mul_le_mul_of_nonneg_left d (Nat.cast_nonneg v)]
  filter_upwards [energy_obstruction b.diag hb ht ht.tp hi b.amplifies
    (by linarith only [hg]) (by linarith only [hg, hh]) hgap',
    eventually_gt_atTop 0] with n hno hn
  obtain ⟨c, hc⟩ := Twirl.exists_scale b.diag hi hU.error n
  refine ⟨c, ?_⟩
  rintro ⟨Z, D, hZ, hD, hdZ, hdD, he⟩
  let K := many b.diag (Fin n)
  have hb' : Binary (b.layout.pow n) := Binary.array fun _ => hb
  have hw := hU.width.subset (b.layout.supp_pow n)
  obtain ⟨s, hs⟩ := Twirl.packet_approx K (ind_pow b.diag n hi) hn hc (Z := Z) (D := D) he
  refine hno _ _ ?_ ?_ (Twirl.packet_divisible K s hb' ?_)
    (Twirl.packet_divisible K s hb' ?_) hs
  · rw [sub_sub_eq_add_sub, add_sub_right_comm]
    exact Twirl.packet_tp K s hb' hw hZ
  · rw [← add_assoc]
    exact Twirl.packet_tp K s hb' hw hD
  · intro x
    obtain ⟨k, hk⟩ := hdZ x
    exact ⟨k, by rw [hk, zpow_neg, zpow_natCast, div_eq_mul_inv, mul_comm]⟩
  · intro x
    rw [DivBy, ← Nat.cast_mul, zpow_natCast]
    exact hdD x

end OAI.NumberTheory.Transcendence.Tensor.Robust
