module
public import OAI.NumberTheory.RankCircuits.DeskTheory.Band

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Square


namespace Tin
open Real

def side (x : ℝ) : ℕ := ⌈exp x⌉₊

theorem side_pos (x : ℝ) : 0 < side x := by unfold side; positivity

instance (x : ℝ) : NeZero (side x) := ⟨(side_pos x).ne'⟩

theorem side_lo (x : ℝ) : exp x ≤ side x := Nat.le_ceil _

theorem side_hi (x : ℝ) : (side x : ℝ) < exp x + 1 :=
  Nat.ceil_lt_add_one (exp_pos _).le

theorem log_side_lo (x : ℝ) : x ≤ log (side x) := by
  simpa using log_le_log (exp_pos _) (side_lo x)

theorem log_side_hi {x : ℝ} (hx : 0 ≤ x) : log (side x) ≤ x + 1 := by
  apply (log_le_iff_le_exp (Nat.cast_pos.mpr (side_pos _))).mpr
  rw [exp_add]
  nlinarith [side_hi x, add_one_le_exp 1, add_one_le_exp x]

abbrev X (x : ℝ) := Fin (side x)

def put {x} (i : X x) : ℤ := i.val

def In (x : ℝ) (n : ℤ) := 0 ≤ n ∧ (n : ℝ) < exp x

theorem in_put {x} (i : X x) : In x (put i) :=
  ⟨Int.natCast_nonneg _, by simpa [put] using Nat.lt_ceil.mp i.isLt⟩

theorem inj_put (x : ℝ) : Function.Injective (@put x) :=
  fun _ _ h => Fin.ext (Int.ofNat_inj.mp h)


theorem In.surj {x n} (h : In x n) : ∃ i : X x, put i = n :=
  ⟨⟨n.toNat,Nat.lt_ceil.mpr (by rw [← Int.cast_natCast,Int.toNat_of_nonneg h.1]; exact h.2)⟩,
    Int.toNat_of_nonneg h.1⟩

theorem In.abs {x n} (h : In x n) : |(n : ℝ)| < exp x :=
  (abs_of_nonneg (show (0:ℝ) ≤ n by exact_mod_cast h.1)).symm ▸ h.2

theorem In.diam {x m n} (h : In x m) (k : In x n) :
    |(m : ℝ) - n| < exp x := by
  obtain ⟨a,b⟩ := h
  obtain ⟨c,d⟩ := k
  have : (0:ℝ) ≤ n := by positivity
  have : (0:ℝ) ≤ m := by positivity
  rw [abs_lt]; constructor <;> linarith

theorem mod_inj {m n : ℤ} {d : ℕ} (h : |(m : ℝ) - n| < d)
    (k : (m : ZMod d) = n) : m = n := by
  have r : |m - n| < (d : ℤ) := by exact_mod_cast h
  have dvd : (d : ℤ) ∣ m - n :=
    Int.modEq_iff_dvd.mp ((ZMod.intCast_eq_intCast_iff ..).mp k.symm)
  by_contra g
  exact r.not_ge (Int.le_of_dvd (abs_pos.mpr (sub_ne_zero.mpr g)) (by simpa using dvd))

variable {α I : Type} [Finite I] [Finite α] [Nonempty α]


theorem log_card {x : ℝ} {f : α → I → ℤ} (hf : Function.Injective f)
    (h : ∀ a b i, |(f a i : ℝ) - f b i| < exp x) :
    log (Nat.card α) ≤ Nat.card I * log (side x) := by
  have c := Nat.card_le_card_of_injective (fun a i => (f a i : ZMod (side x)))
    (fun _ _ e => hf (funext fun i =>
      mod_inj ((h _ _ i).trans_le (side_lo _)) (congrFun e i)))
  rw [Nat.card_fun, Nat.card_zmod] at c
  simpa [log_pow] using log_le_log (Nat.cast_pos.mpr Nat.card_pos) (Nat.cast_le.mpr c)


theorem log_card_le {x : ℝ} (hx : 0 ≤ x) {f : α → I → ℤ} (hf : Function.Injective f)
    (h : ∀ a i, |(f a i : ℝ)| ≤ exp x) :
    log (Nat.card α) ≤ Nat.card I * (x+2) := by
  refine le_trans (log_card (x := x+1) hf (fun a b i => ?_))
    (mul_le_mul_of_nonneg_left
      ((log_side_hi (by positivity)).trans_eq (by ring)) (by positivity))
  rw [exp_add]
  apply lt_of_le_of_lt ((abs_sub _ _).trans (add_le_add (h _ i) (h _ i)))
  nlinarith [add_one_lt_exp (one_ne_zero : (1:ℝ) ≠ 0), exp_pos x]

end Tin
end OAI.NumberTheory.RankCircuits.Square
