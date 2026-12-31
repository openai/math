module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Spool
import OAI.NumberTheory.Langlands.GaloisReciprocity.Climate.Tag

/-! Cap on readings, low k from initial low and hot prefix. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

variable {K : Type} (a : Pad K)

lemma temp_nonneg : 0 ≤ temp a := by unfold temp; positivity

variable [NeZero a.radix]

lemma row_log : log (Nat.card (Row a)) = a.digits * a.g := by
  change log (Nat.card (Fin a.digits → Fin a.radix)) = _
  simp [log_pow, Pad.g]

lemma word_log : log (Nat.card (Word a)) = a.size := by
  change log (Nat.card (Fin a.layers → Row a)) = _
  rw [Nat.card_fun, Nat.card_fin, Nat.cast_pow, log_pow, row_log, Pad.size, mul_assoc]

lemma select_log (P : Fin a.layers → Prop) :
    log (Nat.card (Select a P)) = Nat.card (Subtype P) * (a.digits * a.g) := by
  change log (Nat.card (Subtype P → Row a)) = _
  rw [Nat.card_fun, Nat.cast_pow, log_pow, row_log]

section
variable [NormedField K] {a}

omit [NeZero a.radix] in
lemma half_g (ha : a.Valid) : 1/2 ≤ a.g := by
  apply le_trans (b := log 2)
  · linarith [Real.one_sub_inv_le_log_of_pos (x := 2) (by norm_num)]
  · exact Real.log_le_log (by norm_num) (by exact_mod_cast ha.radix.two_le)

omit [NeZero a.radix] in
lemma g_pos (ha : a.Valid) : 0 < a.g :=
  lt_of_lt_of_le (by norm_num) (half_g ha)

omit [NeZero a.radix] in
lemma size_pos (ha : a.Valid) : 0 < a.size := by
  have := ha.layers; have := ha.digits; have := g_pos ha
  unfold Pad.size
  positivity

omit [NeZero a.radix] in
lemma temp_scale (ha : a.Valid) : (temp a) ^ 2 * a.size = 1 := by
  rw [temp, div_pow, sq_sqrt (size_pos ha).le, div_mul_cancel₀ _ (size_pos ha).ne', one_pow]

omit [NeZero a.radix] in
lemma row_scale (ha : a.Valid) :
    (temp a) ^ 2 * (a.digits * a.g) = 1 / a.layers := by
  apply (eq_div_iff (by exact_mod_cast ha.layers.ne')).2
  convert temp_scale ha using 1
  rw [Pad.size]
  ring

lemma select_log_le (ha : a.Valid) (P : Fin a.layers → Prop) :
    log (Nat.card (Select a P)) ≤ a.size := by
  rw [select_log, Pad.size, mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ (by have := g_pos ha; positivity)
  exact_mod_cast (Nat.card_le_card_of_injective _ Subtype.val_injective).trans (Nat.card_fin _).le

end

lemma tail_orbit (k : ℕ) (x y : a.Word) :
    (tail a k).Orbit x y ↔ a.same k x y := by
  change (fun i : Fin a.layers => if _ : k ≤ i.val then y i else x i) = y ↔ _
  constructor
  · intro h i hi
    simpa only [dite_eq_right (not_le.mpr hi)] using congrFun h i
  · intro h
    funext i
    split
    · rfl
    · exact h _ (by omega)

lemma split (k : ℕ) : (tail a k).Apart (head a k) := by
  intro x t h
  funext i
  simp only [tail, head, select]
  split <;> split <;> first | rfl | omega

variable {a} {S : Static} {C : Climate S} (h : C.Valid)
    {Core : Alphabet} (v : Port (Word a) Core)
include h

lemma low_eq (k : ℕ) : low C v k =
    C.tag (all v) (-temp a) + C.tag ((head a k).trans (all v)) (temp a) := by
  rw [low, h.tag_cancel_joint ((split a k).post (all v)), neg_neg]
  congr 1
  apply h.tag_eq_cold (neg_nonpos.mpr (temp_nonneg a))
  intro x y
  unfold Port.Orbit
  simp only [Port.Apart.get_pair, Port.Apart.put_pair, Port.put_trans,
    Port.get_trans, Port.get_put, Port.put_put]
  suffices ∀ z w : Word a,
      (tail a k).put ((head a k).put z ((head a k).get w)) ((tail a k).get w) = w by rw [this]
  intro z w
  funext i
  simp only [head, tail, select]
  split
  · rfl
  · rw [dite_eq_left (by omega)]

lemma low_init : low C v 0 = C.tag (all v) (-temp a) := by
  apply h.tag_eq_cold (neg_nonpos.mpr (temp_nonneg a))
  intro x y
  rw [Port.orbit_trans, tail_orbit, and_iff_left]
  intro i hi
  omega

lemma low_end : low C v a.layers = 0 := by
  unfold low
  apply dist_eq_zero.mp
  rw [← h.tag_zero ((tail a a.layers).trans (all v)), h.dist_tag, select_log]
  have : IsEmpty {i : Fin a.layers // a.layers ≤ i.val} := ⟨fun ⟨i,hi⟩ => by omega⟩
  simp

variable [NormedField K]

lemma low_cap (ha : a.Valid) (k : ℕ) : dist (low C v k) 0 ^ 2 ≤ 1 := by
  rw [← pairing_self, low, h.pairing_tag, neg_mul_neg, ← pow_two]
  exact (mul_le_mul_of_nonneg_left (select_log_le ha _) (sq_nonneg _)).trans_eq (temp_scale ha)

lemma high_val (ha : a.Valid) (f : Phase a Core) : dist (high C f) 0 ^ 2 = 1 / a.layers := by
  rw [← pairing_self, high, h.pairing_tag, row_log, ← pow_two, row_scale ha]

lemma high_cap (ha : a.Valid) (f : Phase a Core) : dist (high C f) 0 ^ 2 ≤ 1 := by
  rw [high_val h ha]
  exact div_le_self zero_le_one (by exact_mod_cast ha.layers)

lemma low_thermal (ha : a.Valid) :
    pairing (low C v 0) (C.thermal _ (-temp a)) = 1 := by
  rw [low_init h, h.pairing_tag_thermal, word_log, neg_mul_neg, ← pow_two, temp_scale ha]

omit h in
lemma label_log (ha : a.Valid) :
    log (Nat.card (Label a Core)) ≤ log (Nat.card Core) + 2*a.depth := by
  have r : 1 ≤ (a.layers : ℝ) := by exact_mod_cast ha.layers
  have d : 1 ≤ (a.digits : ℝ) := by exact_mod_cast ha.digits
  have d' : 1/2 ≤ a.digits * a.g := (half_g ha).trans (le_mul_of_one_le_left (g_pos ha).le d)
  have c : a.digits * a.g ≤ a.size := by
    rw [Pad.size, mul_assoc]
    exact le_mul_of_one_le_left (by linarith) r
  have p := ha.depth
  have m := ha.margin
  have seed : log (Nat.card (Seed a)) ≤ a.depth + 1 := by
    rw [show Nat.card (Seed a) = span a from Nat.card_fin _]
    apply (log_le_iff_le_exp (by exact_mod_cast NeZero.pos _)).mpr
    rw [exp_add]
    apply (Nat.ceil_lt_add_one (exp_pos a.depth).le).le.trans
    have : 1 ≤ exp a.depth := one_le_exp_iff.mpr (by linarith)
    nlinarith [Real.add_one_le_exp 1]
  change log (Nat.card (Core × Seed a × Row a)) ≤ _
  have nz (X : Alphabet) : (Nat.card X : ℝ) ≠ 0 := by exact_mod_cast (Nat.card_pos (α := X)).ne'
  rw [Nat.card_prod, Nat.card_prod, Nat.cast_mul, Nat.cast_mul,
    log_mul (nz Core) (mul_ne_zero (nz _) (nz _)), log_mul (nz _) (nz _), row_log]
  linarith

lemma head_cap (ha : a.Valid) (k : ℕ) :
    dist (C.tag ((head a k).trans (all v)) (temp a)) 0 ^ 2 ≤ 1 := by
  rw [← pairing_self, h.pairing_tag, ← pow_two]
  exact (mul_le_mul_of_nonneg_left (select_log_le ha _) (sq_nonneg _)).trans_eq (temp_scale ha)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
