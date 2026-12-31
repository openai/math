module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High.Hermite
public import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.Words
import OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High.Bound
import Mathlib.Data.Nat.Choose.Bounds

/-!
# Rational High interpolator

We use `𝓞 Q` to keep output/markers over the same ring. Here `Q` is
the rational subfield as a GField, `N` an integer (`Q_0` in the
manuscript). Work on any alphabet `A`, later `Ω`.

The per-bit High construction uses moments `L i` obtained by
projecting `pre` to a sector. This file packages all size estimates
needed to construct the moments recursively and use the interpolator
between a leading digit and a centered prediction.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High

open NumberField Finset Real

variable {A : Type*} (k N : ℕ)

def marker (e γ : A → 𝓞 Q) : A → 𝓞 Q := (N : ℕ) * e + γ

def pre (M : A → 𝓞 Q) (L : ℕ → A → 𝓞 Q) (i : ℕ) :=
  -∑ j ∈ range i, i.choose j * (-M) ^ (i-j) * L j

lemma centered_error (M : A → 𝓞 Q) (L : ℕ → A → 𝓞 Q) (i : ℕ) :
    center M L i = L i - pre M L i := by
  rw [center_eq, pre, sub_neg_eq_add, add_comm]

def corr (i : ℕ) (γ : A → 𝓞 Q) : A → 𝓞 Q :=
  fun a => correction k N (zed (γ a)) i

def centeredCoeff (i : ℕ) (e γ : A → 𝓞 Q) : A → 𝓞 Q :=
  fun a => centered k N (zed (γ a)) (zed (e a)) i

def out (e γ : A → 𝓞 Q) (L : ℕ → A → 𝓞 Q) :=
  (N : A → 𝓞 Q)^(4*k)*e*L 0 + ∑ i ∈ range (4*k+1), corr k N i γ * L i

def IsBit (e : A → 𝓞 Q) : Prop := ∀ a, e a = 0 ∨ e a = 1

lemma IsBit.fits {e : A → 𝓞 Q} (he : IsBit e) : Fits e 0 := by
  intro a
  rw [exp_zero,smallAt_Q]
  rcases he a with h|h <;> simp [h]

lemma out_predict {e γ : A → 𝓞 Q} (L : ℕ → A → 𝓞 Q) (he : IsBit e) :
    out k N e γ L =
      (∑ i ∈ range (4*k+1), ((hermite k N).coeff i : A → 𝓞 Q) * L i) -
      ∑ i ∈ Ico k (4*k+1), centeredCoeff k N i e γ * center (marker N e γ) L i := by
  funext a
  apply zed.injective
  simpa [out,corr,centeredCoeff,marker,center] using
    interpolate k N (zed (γ a)) (fun i => zed (L i a)) (e := zed (e a))
      (by rcases he a with h|h <;> simp [h])

structure BigMarker (k N : ℕ) (q w : ℝ) : Prop where
  w_ge : 100 ≤ w
  gap : 100*w ≤ q
  k_small : ((4*k+1 : ℕ) : ℝ) ≤ exp w
  N_small : N ≤ exp q

variable {k N} {q w : ℝ}

namespace BigMarker

variable (h : BigMarker k N q w) {e γ : A → 𝓞 Q} {L : ℕ → A → 𝓞 Q}
include h

lemma w_nonneg : 0 ≤ w := (by norm_num : (0:ℝ) ≤ 100).trans h.w_ge

lemma q_ge : w ≤ q := by linarith [h.w_nonneg, h.gap]

lemma marker_width (he : IsBit e) (hγ : Fits γ w) :
    Fits (marker N e γ) (q + w) := by
  have : Fits ((N : A → 𝓞 Q)*e) (q+0) :=
    Fits.mul (by simpa only [Pi.natCast_def] using Fits.natCast h.N_small) he.fits
  rw [add_zero] at this
  exact (this.add (hγ.mono h.q_ge)).mono (by linarith [h.w_ge])

lemma pre_width {M : A → 𝓞 Q} (hM : Fits M (q+w)) {i : ℕ} (hi : i ≤ 4*k)
    (hL : ∀ j < i, Fits (L j) (w + j*(q+4*w))) :
    Fits (pre M L i) (i*(q+4*w)) := by
  have hi' : i ≤ exp w := (Nat.cast_le.mpr (by omega : i ≤ 4*k+1)).trans h.k_small
  unfold pre
  apply Fits.neg
  rw [← sub_add_cancel (i*(q+4*w)) w]
  apply Fits.sum _ (by simpa using hi')
  intro j hj
  have hj' := mem_range.mp hj
  have hc : Fits (i.choose j : A → 𝓞 Q) (((i-j : ℕ) : ℝ)*w) := by
    rw [Pi.natCast_def]
    apply Fits.natCast
    rw [← Nat.choose_symm hj'.le, exp_nat_mul]
    refine (Nat.cast_le.mpr (Nat.choose_le_pow ..)).trans ?_
    rw [Nat.cast_pow]
    exact pow_le_pow_left₀ (Nat.cast_nonneg _) hi' _
  refine ((hc.mul (hM.neg.pow _)).mul (hL j hj')).mono ?_
  rw [Nat.cast_sub hj'.le]
  linarith only [mul_le_mul_of_nonneg_right (show (j:ℝ)+1 ≤ i by exact_mod_cast hj') h.w_nonneg]

lemma corr_width (hγ : Fits γ w) {i : ℕ} (hi : i ≤ 4*k) :
    Fits (corr k N i γ) ((4*k : ℝ)*q - i*(q+4*w)) := by
  intro a
  rw [smallAt_Q,corr,map_intCast,Int.cast_id]
  specialize hγ a
  rw [smallAt_Q] at hγ
  have hc := correction_bound (Q := (N : ℤ)) (r := exp q)
    (by simpa using h.N_small)
    (one_le_exp_iff.mpr (sub_nonneg.mpr h.q_ge))
    (γ := zed (γ a)) (by
      calc
        _ ≤ exp w * exp (q-w) := mul_le_mul_of_nonneg_right hγ (exp_pos _).le
        _ = _ := by rw [← exp_add, add_sub_cancel]) hi
  apply le_of_mul_le_mul_right _ (by positivity : 0 < exp q^i * exp (q-w)^k)
  refine hc.trans ?_
  have h96 : 96 ≤ exp w := by linarith [h.w_ge, add_one_le_exp w]
  calc
    _ ≤ exp w^(4*k)*exp q^(4*k) := by gcongr
    _ ≤ _ := by
      simp_rw [← exp_nat_mul, ← exp_add]
      apply exp_le_exp.mpr
      push_cast
      linarith only [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ 4*k by exact_mod_cast hi) h.w_nonneg,
        mul_le_mul_of_nonneg_left h.gap (Nat.cast_nonneg k), mul_nonneg (Nat.cast_nonneg k) h.w_nonneg]

lemma out_width (he : IsBit e) (hγ : Fits γ w)
    (hL : ∀ i, i ≤ 4*k → Fits (L i) (w + i*(q+4*w))) :
    Fits (out k N e γ L) (4*k*q + 3*w) := by
  unfold out
  refine Fits.mono (w := 4*k*q+w+w+1) (Fits.add ?_ ?_) (by linarith [h.w_ge])
  · have hN : Fits (N : A → 𝓞 Q) q := by rw [Pi.natCast_def]; exact Fits.natCast h.N_small
    refine (((hN.pow (4*k)).mul he.fits).mul (hL 0 (Nat.zero_le _))).mono ?_
    push_cast
    linarith [h.w_nonneg]
  · apply Fits.sum _ (by rw [card_range]; exact h.k_small)
    intro i hi
    have hi' : i ≤ 4*k := Nat.lt_succ_iff.mp (mem_range.mp hi)
    exact ((h.corr_width hγ hi').mul (hL _ hi')).mono (by linarith)

end BigMarker

/-! ## Extracting a bit string -/

def bit (p : Nat.Primes) (i : ℕ) (x : 𝓞 Q) : 𝓞 Q :=
  ((((zed x : ZMod p).val / 2^i) % 2 : ℕ) : 𝓞 Q)

lemma isBit_bit (p : Nat.Primes) (i : ℕ) (x : A → 𝓞 Q) :
    IsBit (fun a => bit p i (x a)) := by
  intro a
  unfold bit
  rcases Nat.mod_two_eq_zero_or_one ((zed (x a) : ZMod p).val / 2^i) with h|h <;> simp [h]

private lemma binary (x n : ℕ) :
    (∑ i ∈ range n, 2^i * (x / 2^i % 2)) + 2^n * (x / 2^n) = x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [sum_range_succ, add_assoc, pow_succ, mul_assoc, ← mul_add,
      ← Nat.div_div_eq_div_mul, Nat.mod_add_div]
    exact ih

lemma sum_bit (p : Nat.Primes) {b : ℕ} (hb : (p : ℕ) ≤ 2^b) (x : 𝓞 Q) :
    red Q p 1 (∑ i ∈ range b, (2:𝓞 Q)^i * bit p i x) = red Q p 1 x := by
  have : NeZero (p:ℕ) := ⟨p.prop.ne_zero⟩
  let y : ZMod p := zed x
  have hy := binary y.val b
  rw [Nat.div_eq_of_lt (y.val_lt.trans_le hb),mul_zero,add_zero] at hy
  have he : (∑ i ∈ range b, (2:𝓞 Q)^i * bit p i x) = y.val := by
    simpa [bit,y] using congrArg (Nat.cast (R := 𝓞 Q)) hy
  rw [he,Q_mod_eq,map_natCast,Int.cast_natCast]
  change (y.val : ZMod ((p:ℕ)^1)) = (zed x : ZMod ((p:ℕ)^1))
  rw [pow_one]
  exact ZMod.natCast_zmod_val y

/-- Center moments depend just on earlier or equal indices. -/
lemma center_congr {M : A → 𝓞 Q} {L L' : ℕ → A → 𝓞 Q} {i : ℕ}
    (h : ∀ j ≤ i, L j = L' j) : center M L i = center M L' i := by
  unfold center
  exact sum_congr rfl (fun j hj => by rw [h j (Nat.lt_succ_iff.mp (mem_range.mp hj))])

lemma center_update (M : A → 𝓞 Q) (L : ℕ → A → 𝓞 Q) (i : ℕ) (v : A → 𝓞 Q) :
    center M (Function.update L i v) i = v - pre M L i := by
  rw [centered_error,Function.update_self]
  congr 1
  unfold pre
  congr 1
  exact sum_congr rfl (fun j hj => by rw [Function.update_of_ne (mem_range.mp hj).ne])

end OAI.NumberTheory.Langlands.WeightMonodromy.Pulse.High
