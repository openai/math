module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil.Spool

/-! Jitter count, one digit. Distinct crossing seeds give distinct integer cuts. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil

open ArithmeticGeometry.Langlands.Pack Real
open scoped Fin.CommRing

private lemma seed_count (n : ℕ) [NeZero n] {x y : ℝ} (h : x ≤ y)
    (s : Set (Fin n))
    (cross : ∀ t ∈ s, ⌊x + (t.val:ℝ)/n⌋ ≠ ⌊y + (t.val:ℝ)/n⌋) :
    (FinLaw.unif (Fin n)).prob s ≤ y - x + 1 / n := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  let pool := Finset.Ioc ⌊x*n⌋ ⌊y*n⌋
  let k (t : Fin n) := ⌊y + (t.val:ℝ)/n⌋
  let mark (t : Fin n) : ℤ := k t * n - (t.val : ℤ)
  have mem (t : Fin n) (ht : t ∈ s) : mark t ∈ pool := by
    have lt : ⌊x + (t.val:ℝ)/n⌋ < k t :=
      (Int.floor_mono (by gcongr)).lt_of_ne (cross t ht)
    have lo : x*n + (t.val:ℝ) < (k t : ℝ)*n := by
      rw [← div_lt_iff₀ hn, add_div, mul_div_cancel_right₀ _ hn.ne']
      exact Int.floor_lt.mp lt
    have hi : (k t : ℝ)*n ≤ y*n + (t.val:ℝ) := by
      rw [← le_div_iff₀ hn, add_div, mul_div_cancel_right₀ _ hn.ne']
      exact Int.floor_le _
    unfold pool
    rw [Finset.mem_Ioc, Int.floor_lt, Int.le_floor]
    dsimp [mark]
    push_cast
    constructor <;> linarith
  have inj : Function.Injective mark := by
    intro t u e
    unfold mark at e
    apply Fin.ext
    rcases lt_trichotomy (k t) (k u) with l | l | l
    · have := mul_le_mul_of_nonneg_right (show k t + 1 ≤ k u by omega)
        (show (0:ℤ) ≤ n by positivity)
      rw [add_mul, one_mul] at this
      omega
    · rw [l] at e; omega
    · have := mul_le_mul_of_nonneg_right (show k u + 1 ≤ k t by omega)
        (show (0:ℤ) ≤ n by positivity)
      rw [add_mul, one_mul] at this
      omega
  let f (t : s) : pool := ⟨mark t, mem t t.property⟩
  have bound := Nat.card_le_card_of_injective f (fun _ _ e =>
    Subtype.ext (inj (congrArg (Subtype.val (p := (· ∈ pool))) e)))
  rw [FinLaw.prob_unif, Nat.card_fin, div_le_iff₀ hn, add_mul,
    div_mul_cancel₀ _ hn.ne']
  apply (Nat.cast_le (α := ℝ)).mpr bound |>.trans
  rw [Nat.card_eq_fintype_card, Fintype.card_coe]
  dsimp [pool]
  rw [Int.card_Ioc, ← Int.cast_natCast, Int.toNat_of_nonneg]
  · push_cast
    linarith [Int.floor_le (y*n), Int.lt_floor_add_one (x*n)]
  · exact sub_nonneg.mpr (Int.floor_mono (by gcongr))

variable {K : Type} (a : Pad K) [NeZero a.radix]

lemma digit_add (x : UnitAddCircle) (t : Seed a) (i : Fin a.radix) :
    digit a (x + cell i) t = digit a x t + i := by
  rw [digit, add_right_comm, cell, ← ZMod.toAddCircle_natCast,
    Parcel.cell_add, map_add, map_natCast, Fin.cast_val_eq_self]
  rfl

lemma digit_sub (x : UnitAddCircle) (t : Seed a) (i : Fin a.radix) :
    digit a (x - cell i) t = digit a x t - i := by
  rw [eq_sub_iff_add_eq, ← digit_add, sub_add_cancel]

private lemma prob_digit_real {x y : ℝ} (h : x ≤ y) :
    (FinLaw.unif (Seed a)).prob {t | digit a x t ≠ digit a y t} ≤
      a.radix * (y-x) + 1 / span a := by
  rw [mul_sub]
  apply seed_count _ (by gcongr)
  intro t h e
  apply h
  have hp : (a.radix : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne _
  simp only [digit, offset, ← AddCircle.coe_add, Parcel.cell_coe, mul_add,
    ← div_div, mul_div_cancel₀ _ hp, e]

lemma prob_digit (x y : UnitAddCircle) :
    (FinLaw.unif (Seed a)).prob {t | digit a x t ≠ digit a y t} ≤
      a.radix * dist x y + 1 / span a := by
  induction x using QuotientAddGroup.induction_on with
  | _ x =>
    induction y using QuotientAddGroup.induction_on with
    | _ y =>
      change (FinLaw.unif (Seed a)).prob {t | digit a (x : UnitAddCircle) t ≠
          digit a (y : UnitAddCircle) t} ≤ a.radix * dist (x : UnitAddCircle) y + _
      rw [dist_eq_norm, ← AddCircle.coe_sub, UnitAddCircle.norm_eq]
      let z := y + (round (x-y) : ℝ)
      have e : (y : UnitAddCircle) = z := by simp [z]
      rw [e, sub_sub]
      change _ ≤ a.radix * |x-z| + _
      rcases le_total x z with h|h
      · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h)]
        exact prob_digit_real a h
      · rw [abs_of_nonneg (sub_nonneg.mpr h)]
        convert prob_digit_real a h using 2
        ext
        exact ne_comm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Tiles.Veil
