module

public import OAI.NumberTheory.Transcendence.Schanuel.Register.Basic
public import OAI.NumberTheory.Transcendence.Schanuel.Register.MatrixAction

/-!
# Exact digit-window identities
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Transcendence.Schanuel

open Growth MovingFlags Filter
open scoped Alphabet Matrix

variable {ι α β γ : Type}

namespace Bits

variable {n a b : ℕ}

private lemma ediv_mod {r s x y : ℤ} (hr : r ≠ 0) (h : x ≡ y [ZMOD r * s]) :
    x / r ≡ y / r [ZMOD s] := by
  obtain ⟨t,rfl⟩ := Int.modEq_iff_add_fac.mp h
  exact Int.modEq_iff_add_fac.mpr ⟨t, by rw [mul_assoc, Int.add_mul_ediv_left _ _ hr]⟩

lemma cut_intCast (h : a + b ≤ n) (z : ℤ) :
    cut a b (z : Bits n) = ↑(z / 2^a) := by
  rw [cut, ← Int.cast_natCast, Int.natCast_ediv, ZMod.intCast_eq_intCast_iff]
  push_cast
  apply ediv_mod (by positivity)
  rw [← pow_add]
  apply Int.ModEq.of_dvd (pow_dvd_pow 2 h)
  rw [ZMod.val_intCast, Int.ModEq]
  simp

lemma cut_rd (h : a + b ≤ n) (x : ℝ) : cut a b (rd n x) = rd b (x / 2^a) := by
  have : ⌊x / 2^a⌋ = ⌊x⌋ / 2^a := by simpa using Int.floor_div_natCast x (2^a)
  rw [rd, rd, cut_intCast h, this]

end Bits

variable {n a b : ℕ}

namespace Line

lemma cut_rd (h : a + b ≤ n) (x : ℂ) :
    cut a b (rd n x) = rd b (x / 2^a) := by
  rw [show (2:ℂ)^a = ((2^a : ℝ) : ℂ) by push_cast; rfl]
  simp only [cut, rd, Bits.cut_rd h, Complex.div_ofReal_re, Complex.div_ofReal_im]

lemma value_place (h : a + b ≤ n) (x : Line b) :
    value (place a n x) = 2^a * value x := by
  rw [show (2:ℂ)^a = ((2^a : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext <;>
    simp only [value_re, value_im, Complex.mul_re, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero, add_zero,
      place, Bits.place_val h] <;> push_cast <;> rfl

end Line

namespace ComplexDigits

variable [Fintype β] {s : α → ℕ} {t : β → ℕ} {g h : Matrix α β ℂ}

lemma slice_round (hs : ∀ i, s i + b ≤ n) (g : Matrix α β ℂ) (x : ComplexDigits n β) (i : α) :
    slice s b (round g x) i =
      Line.rd b (∑ j, g i j * (x j).value / 2^(s i)) := by
  rw [slice_apply, round_apply, Line.cut_rd (hs i), Finset.sum_div]

lemma slice_round_injectAt (hs : ∀ i, s i + b ≤ n) (ht : ∀ j, t j + b ≤ n)
    (eq : ∀ i j, 2^(t j) * g i j = 2^(s i) * h i j) (x : ComplexDigits b β) :
    slice s b (round g (injectAt t n x)) = round h x := by
  funext i
  rw [slice_round hs, round_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ => ?_
  rw [injectAt_apply, Line.value_place (ht j), ← mul_assoc, mul_comm _ (2 ^ t j), eq]
  rw [mul_assoc, mul_div_cancel_left₀ _ (show (2:ℂ) ^ s i ≠ 0 by simp)]

lemma cut_round_place (h : a + b ≤ n) (g : Matrix α β ℂ) (x : ComplexDigits b β) :
    cut a b (round g (place a n x)) = round g x :=
  slice_round_injectAt (s := fun _ => a) (t := fun _ => a) (fun _ => h) (fun _ => h)
    (fun _ _ => rfl) x

end ComplexDigits

namespace Register

lemma q_cut_place {u : Ultrafilter ι} [Finite β] (g : Matrix β α (UltraGerm u ℂ))
    {n b : ι → ℕ} (i : ι) (h : a + b i ≤ n i) (x : ComplexDigits (b i) β) :
    ComplexDigits.cut a (b i) (q n g i (ComplexDigits.place a (n i) x)) = q b g i x := by
  unfold q
  let := Fintype.ofFinite β
  exact ComplexDigits.cut_round_place h _ _

end Register

namespace Line

private lemma rd_sum_affine_bits [Fintype β] (b : ℕ) (m y : β → ℤ) (w : ℝ) :
    Bits.rd b (w + ∑ j, (m j : ℝ) * y j) =
      Bits.rd b w + ∑ j, m j • (y j : Bits b) := by
  rw [show ∑ j, (m j : ℝ) * y j = ((∑ j, m j * y j : ℤ) : ℝ) by push_cast; rfl]
  rw [Bits.rd, Int.floor_add_intCast]
  simp [Bits.rd, zsmul_eq_mul]

lemma rd_sum_affine [Fintype β] (b : ℕ) (m : β → ℤ) (y : β → ℤ × ℤ) (w : ℂ) :
    rd b (w + ∑ j, (m j : ℂ) * Complex.mk (y j).1 (y j).2) =
      rd b w + ∑ j, m j • (((y j).1, (y j).2) : Line b) := by
  apply Prod.ext <;> simp [rd, rd_sum_affine_bits, Prod.fst_sum, Prod.snd_sum]

lemma rd_sum_nat [Fintype β] (b : ℕ) (m : β → ℤ) (y : β → ℕ × ℕ) (w : ℂ) :
    rd b (w + ∑ j, (m j : ℂ) * Complex.mk (y j).1 (y j).2) =
      rd b w + ∑ j, m j • (((y j).1, (y j).2) : Line b) := by
  simpa only [Int.cast_natCast] using rd_sum_affine b m (fun j => ((y j).1,(y j).2)) w

end Line

lemma ComplexDigits.round_int [Fintype β] (m : Matrix α β ℤ) (x : ComplexDigits n β) :
    round (m.map (Int.castRingHom ℂ)) x = iAct n m x := by
  funext i
  rw [round_apply, iAct_apply]
  simpa only [zero_add, Line.rd_zero, ZMod.natCast_zmod_val] using!
    Line.rd_sum_nat n (m i) (fun j => ((x j).1.val,(x j).2.val)) 0

lemma Register.q_glow [Finite α] [Fintype β] (u : Ultrafilter ι) (n : ι → ℕ)
    (m : ι → Matrix β α ℤ) :
    ∀ᶠ i in u, q n ((matrixGerm u m).map (glow u)) i = ComplexDigits.iAct (n i) (m i)ᵀ := by
  filter_upwards [q_flicker u n (fun i => (m i).map (Int.castRingHom ℂ))] with i hi
  exact hi.trans (funext fun x => ComplexDigits.round_int _ _)

namespace Bits

lemma retain_val (x : Bits n) (a) :
    (x - place a n (cut a n x)).val = x.val % 2^a := by
  have h : x = ↑(x.val % 2^a) + place a n (cut a n x) := by
    rw [place, cut_top_val (by omega), ← Nat.cast_add, Nat.mod_add_div,
      ZMod.natCast_zmod_val]
  rw [sub_eq_iff_eq_add.mpr h]
  exact ZMod.val_natCast_of_lt ((Nat.mod_le ..).trans_lt (ZMod.val_lt x))

end Bits

namespace ComplexDigits

/-- Retain digits strictly below t. -/
def retain (t : β → ℕ) (x : ComplexDigits n β) : ComplexDigits n β :=
  x - injectAt t n (slice t n x)

lemma retain_val_re (t : β → ℕ) (x : ComplexDigits n β) (j : β) :
    (retain t x j).1.val = (x j).1.val % 2 ^ t j := Bits.retain_val ..

lemma retain_val_im (t : β → ℕ) (x : ComplexDigits n β) (j : β) :
    (retain t x j).2.val = (x j).2.val % 2 ^ t j := Bits.retain_val ..

lemma retain_value (t : β → ℕ) (x : ComplexDigits n β) (j : β) :
    (retain t x j).value + 2^t j * Complex.mk (↑((x j).1.val / 2^t j)) (↑((x j).2.val / 2^t j))
      = (x j).value := by
  rw [show (2:ℂ)^t j = ((2^t j : ℝ) : ℂ) by push_cast; rfl]
  apply Complex.ext
  · simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, Line.value_re, retain_val_re]
    exact_mod_cast Nat.mod_add_div (x j).1.val (2^t j)
  · simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      add_zero, Line.value_im, retain_val_im]
    exact_mod_cast Nat.mod_add_div (x j).2.val (2^t j)

lemma slice_round_int [Fintype β] {s : α → ℕ} {t : β → ℕ}
    {g : Matrix α β ℂ} {m : Matrix α β ℤ}
    (hs : ∀ i, s i + b ≤ n)
    (eq : ∀ i j, 2 ^ t j * g i j = 2 ^ s i * m i j)
    (x : ComplexDigits n β) :
    slice s b (round g x) = slice s b (round g (retain t x)) + iAct b m (slice t b x) := by
  funext i
  rw [Pi.add_apply, slice_round hs, slice_round hs, iAct_apply]
  refine Eq.trans ?_ (Line.rd_sum_nat b (m i)
    (fun j => ((x j).1.val / 2^t j,(x j).2.val / 2^t j)) _)
  congr 1
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← retain_value t, mul_add, add_div, ← mul_assoc _ (2 ^ t j), mul_comm _ (2 ^ t j),
    eq, mul_assoc, mul_div_cancel_left₀ _ (show (2:ℂ) ^ s i ≠ 0 by simp)]

end ComplexDigits

end OAI.NumberTheory.Transcendence.Schanuel
