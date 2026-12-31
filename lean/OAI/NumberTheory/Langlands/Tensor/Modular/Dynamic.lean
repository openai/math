module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic.Game.Recursion
public import OAI.NumberTheory.Langlands.Tensor.Modular.Pad
public import OAI.NumberTheory.Langlands.Tensor.Modular.Boolean

/-!
# Dynamic powering, asymptotics
-/

public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic

open Filter

variable {X α β K : Type} [Field K] {A : Format X α} {D : Format X β}
  {t u : α → K} {y : β → K} {C w B L δ : ℝ}

private theorem grows {a : ℝ} (ha : 0 < a) (b : ℝ) :
    ∀ᶠ n : ℕ in atTop, b ≤ a*n := by
  simpa using slack ha b

private def Splits (K : Type) [Field K] (C : ℝ) : Prop :=
  ∀ x : K, ∃ z : Bool → K, x = ∑ a, z a ∧ ∀ a, Side a (z a) C

private theorem Splits.mono [CharZero K] {d : ℝ} (h : Splits K C) (le : C ≤ d) :
    Splits K d := by
  intro x
  obtain ⟨z, eq, hz⟩ := h x
  exact ⟨z, eq, fun a => (hz a).mono le⟩

variable [NumberField K] [Finite α] [Finite β]

private theorem coarse (ht : ∀ i, IsIntegral ℤ (t i))
    (hy : ∀ i, IsIntegral ℤ (y i)) (d : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ d ≤ C ∧ Fits α C ∧ Fits β C ∧
      (∀ i, Bits (t i) C) ∧ (∀ i, Bits (y i) C) ∧ Splits K C := by
  obtain ⟨a, a0, ha⟩ := exists_fits α
  obtain ⟨b, b0, hb⟩ := exists_fits β
  obtain ⟨r, r0, hr⟩ := exists_bits t ht
  obtain ⟨s, s0, hs⟩ := exists_bits y hy
  obtain ⟨c, c0, hc⟩ := Side.split K
  refine ⟨a+b+r+s+c+|d|, by positivity, ?_, ha.mono ?_, hb.mono ?_,
    fun i => (hr i).mono ?_, fun i => (hs i).mono ?_, Splits.mono hc ?_⟩
  all_goals linarith [abs_nonneg d, le_abs_self d]

variable [Finite X]

private theorem slot
    (hy : y ≠ 0)
    (hw : 1 ≤ w) (hc : w ≤ C)
    (hδ : 0 < δ)
    (hB : 0 ≤ B) (hL : 1 ≤ L)
    (tiny : (L + (3*L+B)) * 2^(-w) ≤ 1)
    (size : Fits α C)
    (supply_size : Fits β C)
    (supply_bits : ∀ i, Bits (y i) C)
    (split : Splits K C)
    (ht : ∀ i, Bits (t i) (L-1))
    (hu : ∀ i, Bits (u i) B)
    (err : ∀ i, Error (t i - u i) (-4*L))
    (cheap : Cheap A u D y w) :
    SoftCheap A t D y (1 - L*δ + 10*C) (1 + C*δ + 10*w) := by
  obtain ⟨s, hs⟩ := eventually_atTop.mp cheap
  filter_upwards [grows hδ 1, grows (a := 2^(-w)*δ) (by positivity) s] with m cutoff cash
  rw [mul_assoc] at cash
  have input : Game A u D y C w (δ*m) (3*L+B) (2^(-w)) L := {
    rates := hw
    room := hc
    cutoff
    bits_nonneg := by linarith
    fraction := rfl
    saving := by linarith
    tiny
    supply_nonzero := hy
    supply_bits
    size
    supply_size
    split
    cash := fun i hi => hs i (by exact_mod_cast cash.trans hi)
  }
  exact (input.finish (Toggle.decompose hL ht hu err) m).mono
    (le_of_eq (by unfold budget; ring)) (le_of_eq (by unfold budget; ring))

private theorem eventually_tiny (hw : 0 < w) (k : ℕ) :
    ∀ᶠ n : ℕ in atTop,
      (L*n + (3*(L*n)+(n : ℝ)^k)) * 2^(-(w*n)) ≤ 1 := by
  filter_upwards [slack_poly hw (8*L) 1, slack_poly hw 2 k] with n h h'
  rw [Real.rpow_neg (by norm_num), ← div_eq_mul_inv, div_le_iff₀ (by positivity)]
  linarith

/-- Sufficient criterion: aiming for Cheap, can achieve high-precision
approximations themselves Cheap. -/
theorem powering (ht : ∀ i, IsIntegral ℤ (t i)) (hy : ∀ i, IsIntegral ℤ (y i))
    (ny : y ≠ 0)
    (h : ∀ c : ℝ, 0 < c → ∀ ε : ℝ, 0 < ε → ∃ k : ℕ,
      ∃ᶠ n : ℕ in atTop,
        ∃ u, (∀ i, Error (tpow t n i - u i) (-c*n)) ∧
          (∀ i, Bits (u i) ((n : ℝ)^k)) ∧
          Cheap (A.pow n) u (D.pow n) (tpow y n) (ε*n)) :
    SoftRate A t D y := by
  intro c hc ε hε
  let w := ε / 20
  have hw : 0 < w := by unfold w; positivity
  obtain ⟨C, C0, hC, size, sz, bit, bits, split⟩ := coarse ht hy w
  have pos := hw.trans_le hC
  let δ := w / C
  have hδ : 0 < δ := by unfold δ; positivity
  have budget_eq : C*δ = w := mul_div_cancel₀ _ pos.ne'
  obtain ⟨L, hL, huge⟩ : ∃ L : ℝ, C+1 ≤ L ∧ c+10*C+2 ≤ L*δ :=
    ⟨_, le_max_left _ _, (div_le_iff₀ hδ).mp (le_max_right _ _)⟩
  obtain ⟨k, freq⟩ := h (4*L) (by linarith) w hw
  obtain ⟨n, ⟨u, err, b, cheap⟩, npos, large, tiny⟩ :=
    (freq.and_eventually ((eventually_ge_atTop 1).and
      ((grows hw 1).and (eventually_tiny (L := L) hw k)))).exists
  have n1 : (1 : ℝ) ≤ n := by exact_mod_cast npos
  have base : C*n ≤ L*n-1 := by nlinarith
  have e := slot (tpow_ne_zero ny n)
    large (mul_le_mul_of_nonneg_right hC (by positivity))
    hδ (by positivity) (by nlinarith) tiny (size.pow n) (sz.pow n) (bits_tpow bits n)
    (split.mono (by nlinarith)) (fun i => (bits_tpow bit n i).mono base)
    b (fun i => (err i).mono (le_of_eq (by ring))) cheap
  apply SoftCheap.of_block ny bit npos e
  · linarith [mul_le_mul_of_nonneg_right huge (show (0 : ℝ) ≤ n by positivity)]
  · rw [mul_right_comm C, budget_eq]
    unfold w at *
    linarith

end OAI.NumberTheory.Langlands.Tensor.Modular.Dynamic
