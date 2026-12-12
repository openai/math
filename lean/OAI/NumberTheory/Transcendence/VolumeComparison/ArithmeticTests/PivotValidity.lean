module

public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ScalarPivot

/-!
# ScalarPivot validity

See `ScalarPivot` for references. Scalar invariants for join and meet.
-/

public section

namespace OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot

variable (x y : ScalarPivot)

lemma loose_join_left (c) : (x.join y).Loose (.inl c) := by
  constructor
  · exact Sum.inl_ne_inr
  · rintro (_|_)
    · exact Or.inl rfl
    · exact Or.inr rfl

lemma loose_join_right {c} (h : y.Loose c) : (x.join y).Loose (.inr c) := by
  constructor
  · exact mt Sum.inr.inj h.1
  · rintro (q|q)
    · exact Or.inl rfl
    · exact h.2 q

lemma card_single : Fintype.card single.C = 1 := Fintype.card_unit

lemma card_join : Fintype.card (x.join y).C = Fintype.card x.C + Fintype.card y.C :=
  Fintype.card_sum

lemma card_meet : Fintype.card (x.meet y).C = Fintype.card x.C + Fintype.card y.C :=
  Fintype.card_sum

lemma meet_eqn_some (q) (c) :
    (x.meet y).eqn (some q) c =
      (x.join y).eqn q c - (x.join y).eqn q (.inl x.anchor) * (x.meet y).eqn none c := by
  cases q <;> cases c <;> simp [meet, join]

private lemma abs_mul_aux {a b : ℤ} (ha : |a| ≤ 1) (hb : |b| ≤ 1) : |a * b| ≤ 1 := by
  rw [abs_mul]
  simpa only [one_mul] using mul_le_mul ha hb (abs_nonneg _) (zero_le_one' ℤ)

lemma single_valid : single.Valid where
  eqn_pivot q := Empty.elim q
  out_pivot q := Empty.elim q
  out_anchor := rfl
  abs_eqn q := Empty.elim q
  abs_out := by simp [single]
  abs_clear q := Empty.elim q

lemma Valid.join {x y : ScalarPivot} (hx : x.Valid) (hy : y.Valid) : (x.join y).Valid where
  eqn_pivot := by rintro (_|_) (_|_) <;> simp [ScalarPivot.join, hx.eqn_pivot, hy.eqn_pivot]
  out_pivot := by rintro (_|_) <;> simp [ScalarPivot.join, hx.out_pivot, hy.out_pivot]
  out_anchor := hy.out_anchor
  abs_eqn := by rintro (_|_) (_|_) <;> simp [ScalarPivot.join, hx.abs_eqn, hy.abs_eqn]
  abs_out := by rintro (_|_) <;> simp [ScalarPivot.join, hx.abs_out, hy.abs_out]
  abs_clear := by
    rintro (q|q) (c|c) <;> simp only [ScalarPivot.join, Sum.elim_inl, Sum.elim_inr]
    · simpa only [zero_mul, sub_zero] using hx.abs_eqn q c
    · simp
    · rw [zero_sub, abs_neg]
      exact abs_mul_aux (hy.abs_eqn ..) (hx.abs_out ..)
    · exact hy.abs_clear ..

lemma Valid.meet {x y : ScalarPivot} (hx : x.Valid) (hy : y.Valid) : (x.meet y).Valid where
  eqn_pivot := by
    rintro (_|(_|_)) (_|(_|_)) <;>
      simp [ScalarPivot.meet, hx.eqn_pivot, hy.eqn_pivot, hx.out_pivot, hy.out_pivot, hx.out_anchor]
  out_pivot := by rintro (_|(_|_)) <;> simp [ScalarPivot.meet, hy.out_pivot]
  out_anchor := hy.out_anchor
  abs_eqn := by
    rintro (_|(_|_)) (_|_)
      <;> simp only [ScalarPivot.meet, Option.elim_none, Option.elim_some, Sum.elim_inl, Sum.elim_inr]
    · exact hx.abs_out ..
    · rw [abs_neg]; exact hy.abs_out ..
    · exact hx.abs_clear ..
    · exact abs_mul_aux (hx.abs_eqn ..) (hy.abs_out ..)
    · simp
    · exact hy.abs_eqn ..
  abs_out := by rintro (_|_) <;> simp [ScalarPivot.meet, hy.abs_out]
  abs_clear := by
    rintro (_|(_|_)) (_|_) <;>
      simp [ScalarPivot.meet, hx.abs_out, hx.abs_clear, hy.abs_clear,
        hy.out_anchor]

end OAI.NumberTheory.Transcendence.VolumeComparison.ScalarPivot
