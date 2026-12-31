module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Economy
import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel.Letters

/-!
# Positive radix, gain, and letters

We will take the positive radix to be the negative one raised
to the panel size `g²`. In negative temperature units this
gives a gain factor g when rescaling positive flags.
Here g grows as the base squared.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel

open Real Stage


lemma log_power (J g : ℕ) : log ((J ^ (g^2) : ℕ)) = (g:ℝ)^2 * log J := by
  rw [Nat.cast_pow, log_pow, Nat.cast_pow]

lemma temp_power (J g : ℕ) (hg : 0 < g) : g * temp (J^(g^2)) = temp J := by
  unfold temp
  rw [log_power, sqrt_mul (sq_nonneg _), sqrt_sq (by positivity), mul_inv,
    ← mul_assoc, mul_inv_cancel₀ (by positivity : (g:ℝ) ≠ 0), one_mul]

lemma sqrt_F (F x : ℝ) (hf : 0 ≤ F) : √(F / x) = √F * (√x)⁻¹ := by
  rw [div_eq_mul_inv, sqrt_mul hf, sqrt_inv]

section
variable {M : Mission} {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
  (P : Panel D)

lemma loss_sum [EN.ReadingComparisonResults]
    {K n : ℕ} [NeZero n] {F : ℝ} {b : Band}
    (hc : L.C.Valid) (hd : D.Good K F n) (hb : FitsBand F b)
    (hs : P.Sized F) (hf : 0 ≤ F) (g : ℝ) (J : ℕ) (gain : g * temp N = temp J) :
    (∑ i, (g * P.loss b i)^2) ≤
      4 * (K * √(F / log J) + temp J * (2 * √nineCost))^2 := by
  simp only [mul_pow, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (P.losses hc hd hb hs) (sq_nonneg _)).trans_eq ?_
  rw [mul_left_comm, ← mul_pow, sqrt_F _ _ hf, sqrt_F _ _ hf]
  change 4 * (g * (K * (√F * temp N) + _))^2 = 4 * (K * (√F * temp J) + _)^2
  rw [← gain]
  ring

variable {k : ℕ} (D) (ℓ : Fin k → Nat.Primes)

def Clean (m : ℕ) (N : ℕ) : Prop :=
  N ≤ m ∧ m ≤ 2 * N ∧ ∀ i, (ℓ i).val ∣ m ∧ (m / (ℓ i)).Coprime (ℓ i)

open Classical in
def gear (N : ℕ) := if h : ∃ m, Clean ℓ m N then h.choose else N

lemma gear_nonzero : gear ℓ N ≠ 0 := by
  unfold gear
  split
  next h => exact (lt_of_lt_of_le (NeZero.pos _) h.choose_spec.1).ne'
  exact NeZero.ne _

/-- Equip a list of letters with the second radix. -/
def panel : Panel D where
  count := k
  ℓ := ℓ
  m := gear ℓ N
  ne := ⟨gear_nonzero ℓ⟩

lemma sized {F : ℝ} (a : ℝ)
    (inj : Function.Injective ℓ)
    (low : ∀ i, 2 < (ℓ i).val) (max : ∀ i, log (ℓ i).val ≤ a)
    (fit : k * a ≤ log N) (range : a ≤ exp F) :
    (panel D ℓ).Sized F := by
  have hprod : (∏ i, (ℓ i).val) ≤ N := by
    rw [← Nat.cast_le (α := ℝ), Nat.cast_prod,
      ← log_le_log_iff (Finset.prod_pos fun i _ => Nat.cast_pos.mpr (ℓ i).property.pos)
        (Nat.cast_pos.mpr (NeZero.pos _)),
      log_prod (fun i _ => Nat.cast_ne_zero.mpr (ℓ i).property.ne_zero)]
    refine le_trans ?_ fit
    simpa using Finset.sum_le_sum (s := Finset.univ) fun i _ => max i
  have h : Clean ℓ (gear ℓ N) N := by
    have e : ∃ m, Clean ℓ m N := exists_radix ℓ inj low N hprod
    rw [gear, dite_eq_left e]; exact e.choose_spec
  obtain ⟨low', high, hm⟩ := h
  refine ⟨inj, fun i => (hm i).1, fun i => (hm i).2, low'.trans ?_, high, fun i => ?_⟩
  · change gear ℓ N ≤ 2 * gear ℓ N
    omega
  · rw [Panel.Letter, card_circle]
    exact (max i).trans range

end

/-- A power of five with given approximate bit budget (nats). -/
def fives (x : ℝ) : ℕ := 5 ^ ⌈x / log 5⌉₊

instance fives_ne (x : ℝ) : NeZero (fives x) :=
  ⟨pow_ne_zero _ (by norm_num)⟩

lemma fives_bits {x : ℝ} (h : 0 ≤ x) :
    log (fives x) ∈ Set.Icc x (x + log 5) := by
  have pos : 0 < log 5 := log_pos (by norm_num)
  rw [fives, Nat.cast_pow, Nat.cast_ofNat, log_pow]
  constructor
  · exact (div_le_iff₀ pos).mp (Nat.le_ceil _)
  · have t := Nat.ceil_lt_add_one (div_nonneg h pos.le)
    rw [← sub_lt_iff_lt_add, lt_div_iff₀ pos, sub_mul, one_mul] at t
    exact sub_le_iff_le_add.mp t.le

/-! ### Trajectory junk data -/

variable {M : Mission} (L : Stage M) (N : ℕ) [NeZero N]

lemma sensor_nonempty : Nonempty (L.Sensor N) :=
  ⟨{
    W := circle N
    key := Unit
    root := ()
    echo := fun _ => 0
    code := fun _ _ _ _ _ => 0
    cool := 0
    warm := 0
  }⟩

lemma hide_nonempty (V : Alphabet) : Nonempty (L.HideSensor N V) :=
  ⟨{
    W := circle N
    O := circle N
    pad := fun _ => 0
    residue := 0
    coarse := fun _ _ => 0
  }⟩

lemma selection_nonempty {L : Stage M} {N : ℕ} [NeZero N] {D : L.Sensor N}
    (P : Panel D) [NeZero P.count] : Nonempty (Selection P) :=
  ⟨{ len := P.count, pick := Function.Embedding.refl _ }⟩

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Parcel
