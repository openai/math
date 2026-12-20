module

public import OAI.NumberTheory.RankCircuits.Sharp.Realize.Fee

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Sharp

open Real

/-- Integer box for padding. -/
abbrev Pad (r : ℝ) := Set.Icc (-⌊r⌋) ⌊r⌋

namespace Pad

variable {r s g : ℝ} {K : Type} [Field K]

def of (z : ℤ) (h : |(z:ℝ)| ≤ r) : Pad r :=
  ⟨z, by constructor <;> cash⟩

lemma bound (x : Pad r) : |(x.1:ℝ)| ≤ r := by
  obtain ⟨x,l,u⟩ := x
  cash

lemma ne (hr : 0 ≤ r) : Nonempty (Pad r) :=
  ⟨of 0 (by simpa)⟩

def read (K : Type) [Field K] (x : Pad r) : K := x.1

lemma inj [CharZero K] : Function.Injective (read (r := r) K) :=
  fun _ _ e => Subtype.ext (Int.cast_injective e)

def sub (x : Pad r) (y : Pad s) : Pad (r+s) :=
  of (x.1 - y.1) (by cash [bound x,bound y])

lemma read_sub (x : Pad r) (y : Pad s) :
    read K (sub x y) = read K x - read K y :=
  Int.cast_sub ..

lemma integer {α : Type} (f : α → Pad (exp g)) :
    Integer g (read K ∘ f) :=
  fun a => ⟨_,rfl,bound (f a)⟩

def price (r : ℝ) := log (Nat.card (Pad r))

lemma price_eq (h : 0 ≤ r) : price r = log (2 * (⌊r⌋:ℝ) + 1) := by
  unfold price Pad
  rw [← Finset.coe_Icc,Finset.coe_sort_coe,Nat.card_eq_finsetCard]
  congr 1
  have := Int.floor_nonneg.mpr h
  cash [Int.card_Icc_of_le (-⌊r⌋) ⌊r⌋ (by cash)]

lemma nonneg (h : 0 ≤ r) : 0 ≤ price r := by
  have := Int.floor_nonneg.mpr h
  rw [price_eq h]; exact log_nonneg (by cash)

lemma upper (h : 1 ≤ g) : price (exp g) ≤ g + 2 := by
  rw [price_eq (exp_pos _).le]
  have e : 2 * (⌊exp g⌋:ℝ) + 1 ≤ 3 * exp g := by cash [add_one_le_exp g]
  lcash

lemma grow (hr : 1 ≤ r) (hs : 1 ≤ s) :
    price (r+s) ≤ price s + 4*r/s := by
  rw [price_eq (by cash), price_eq (by cash), ← sub_le_iff_le_add',
      ← log_div (by cash) (by cash)]
  refine (log_le_sub_one_of_pos (by cash)).trans ?_
  cash

open Barrier

lemma compact_cost (hg : 1 ≤ g) :
    fee (-exp (32*g)) * price (exp g) ≤ exp (-g) := by
  refine (mul_le_mul (cheap (exp_pos _)) (upper hg) (nonneg (exp_pos _).le)
    (by positivity)).trans ?_
  lcash

lemma split_cost (hg : 1 ≤ g) (t : ℝ) :
    -price (exp (8*g)) +
      fee (t + exp (-32*g)) * price (exp (8*g)) +
      fee (-t + exp (-32*g)) * price (exp g + exp (8*g)) ≤ exp (-g) := by
  let d := exp (-32*g)
  have extra := grow (r := exp g) (s := exp (8*g)) (by lcash) (by lcash)
  have miss : 2*d * price (exp (8*g)) ≤ exp (-g)/2 := by
    unfold d
    lcash [upper (g := 8*g) (by cash)]
  have sum := both t (d := d) (exp_pos _).le
  have le : fee (-t+d) ≤ 2 := by
    have : d ≤ 0.5 := by unfold d; lcash
    cash [fee_pos (t := t+d)]
  have low : 2 * (4 * exp g / exp (8*g)) ≤ exp (-g)/2 := by lcash only [hg]
  unfold d at *
  have q := fee_pos (t := -t + exp (-32*g))
  have p := nonneg (exp_pos (8*g)).le
  linear_combination fee (-t + exp (-32*g)) * extra + price (exp (8*g)) * sum +
    (4 * exp g / exp (8*g)) * le + miss + low

end Pad

lemma Integer.pad {K α : Type} [Field K] {x : α → K} {g : ℝ} (h : Integer g x) :
    ∃ f : α → Pad (exp g), x = Pad.read K ∘ f := by
  choose z e b using h
  exact ⟨fun a => Pad.of (z a) (b a),funext e⟩

end OAI.NumberTheory.RankCircuits.Sharp
