module

public import OAI.NumberTheory.Langlands.Tensor.Modular.Reindex

/-! # From strict rates on sufficiently divisible powers to all powers -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Tensor.Modular

open Filter

variable {X α β K : Type} [Field K]

/-- Cheap at high powers (exact Boolean rank), fixed rate. -/
def Cheap (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) (r : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, Rank (A.pow n) (tpow t n) (B.pow n) (tpow u n) (r*n)

/-- Cheap at high powers (with errors), fixed rates. -/
def SoftCheap (A : Format X α) (t : α → K) (B : Format X β) (u : β → K) (d r : ℝ) : Prop :=
  ∀ᶠ n : ℕ in atTop, SoftRank (A.pow n) (tpow t n) (B.pow n) (tpow u n) (d*n) (r*n)

variable {A : Format X α} {B : Format X β} {t : α → K} {u : β → K}
  {r r' d d' : ℝ} {n : ℕ}

theorem eventually_residues (hn : 0 < n) {P : ℕ → Prop}
    (h : ∀ k, ∀ᶠ m in atTop, P (m*n + k)) :
    ∀ᶠ m in atTop, P m := by
  have e : ∀ᶠ m in atTop, ∀ k : Fin n, P (m*n+k) :=
    eventually_all.mpr fun k => h k
  obtain ⟨a, ha⟩ := eventually_atTop.mp e
  filter_upwards [eventually_ge_atTop (a*n)] with l hl
  rw [← Nat.div_add_mod l n, mul_comm]
  exact ha _ ((Nat.le_div_iff_mul_le hn).mpr hl) ⟨_, Nat.mod_lt l hn⟩

private theorem pay (lt : r' < r*n) (k : ℕ) (b : ℝ) :
    ∀ᶠ m : ℕ in atTop, r'*m+b ≤ r * ((m*n+k : ℕ) : ℝ) := by
  filter_upwards [slack lt (b-r*k)] with m hm
  push_cast
  linarith

theorem Cheap.mono (h : Cheap A t B u r) (le : r ≤ r') : Cheap A t B u r' :=
  Eventually.mono h fun _ he => he.mono (mul_le_mul_of_nonneg_right le (by positivity))

variable [Finite X] [Finite α] [Finite β]

private theorem power_any (hu : u ≠ 0) (k : ℕ) :
    ∃ b, Rank (A.pow k) (tpow t k) (B.pow k) (tpow u k) b := by
  obtain ⟨c, _, size⟩ := exists_fits α
  exact ⟨_, Rank.any (tpow_ne_zero hu k) (size.pow k)⟩

theorem Cheap.of_block (hu : u ≠ 0) (hn : 0 < n)
    (h : Cheap (A.pow n) (tpow t n) (B.pow n) (tpow u n) r')
    (lt : r' < r*n) :
    Cheap A t B u r := by
  apply eventually_residues hn
  intro k
  obtain ⟨b, hb⟩ := power_any (A := A) (t := t) (B := B) hu k
  filter_upwards [h, pay lt k b] with m hm pay
  exact (((hm.reindex (.mul ..) (.mul ..)).prod hb).reindex (.add ..) (.add ..)).mono pay

theorem SoftCheap.of_block [CharZero K] (hu : u ≠ 0) {c : ℝ} (ht : ∀ i, Bits (t i) c)
    (hn : 0 < n)
    (h : SoftCheap (A.pow n) (tpow t n) (B.pow n) (tpow u n) d' r')
    (dl : d' < d*n) (rl : r' < r*n) :
    SoftCheap A t B u d r := by
  apply eventually_residues hn
  intro k
  obtain ⟨b, hb⟩ := power_any (A := A) (t := t) (B := B) hu k
  filter_upwards [h, pay dl k (c*k), pay rl k b] with m hm hd hr
  have h' := (hm.reindex (.mul ..) (.mul ..)).prod hb (bits_tpow ht k)
  exact (h'.reindex (.add ..) (.add ..)).mono hd hr

end OAI.NumberTheory.Langlands.Tensor.Modular
