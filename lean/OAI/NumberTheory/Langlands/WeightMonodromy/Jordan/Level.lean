module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Seal
public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Scan
import Mathlib.Tactic.LinearCombination

/-!
# Levels

`Sheet.price` applies the sheet average with weights (local book rates).
`Sheet.value` does the same at the per-word level, multiplying by repetition
count. `Sheet.level` computes visibility entropies (value of covolumes).
These are snapped quantities; cheap errors go to zero here.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Analysis.Langlands

variable {I : Tags} {T : Tube.{0}}

section

variable {Q : Paper}

namespace Sheet

variable (S : Sheet T Q I)

/-- Average at local rate. -/
def price : (∀ n, I n → ℝ) →+ H where
  toFun f := S.avg (fun n i m => m.book.rate * f n i)
  map_zero' := by simp only [Pi.zero_apply, mul_zero]; exact map_zero S.avg
  map_add' f g := by
    rw [← map_add]
    exact congrArg _ (funext fun _ => funext fun _ => funext fun _ => mul_add ..)

theorem price_mono : Monotone S.price :=
  fun _ _ h => S.mono (fun n i m => mul_le_mul_of_nonneg_left (h n i) m.book.rate_nonneg)

theorem price_plain (b : ℕ → ℝ) :
    S.price (plain b) = Q.mass b := S.rate b

theorem pair_price {x y : Ink Q I} (hx : Budgeted x) (hy : Budgeted y)
    {f : ∀ n, I n → ℝ}
    (h : ∀ n i (m : Model Q n),
      pairing (m.book (x n i)) (m.book (y n i)) = m.book.rate * f n i) :
    S.ev x ⬝ S.ev y = S.price f := by
  rw [S.pair hx hy]
  exact congrArg _ (funext fun _ => funext fun _ => funext fun _ => h ..)

theorem diag {x : Ink Q I} (hx : Budgeted x) :
    S.ev x ⬝ S.ev x = S.price (fun n i => (x n i).energy) :=
  S.pair_price hx hx (fun _ _ m => by rw [pairing_self, Book.dist_zero_sq])

end Sheet

theorem limited_std (r : ℝ) : Limited (U.std r) := by
  obtain ⟨n, h⟩ := exists_nat_gt |r|
  refine limited_iff.mpr ⟨n, ?_⟩
  ultra with i
  exact h.le

theorem Sheet.bd_ev (S : Sheet T Q I) (hq : Modest Q) {x : Ink Q I} (hx : Budgeted x) :
    Bd (S.ev x) := by
  obtain ⟨c, hc⟩ := hx
  rw [bd_iff]
  apply ((limited_std c).mul hq).of_le (pr_nonneg _)
  rw [S.diag ⟨c, hc⟩, Paper.entropy, ← Paper.mass_const_mul, ← S.price_plain]
  exact S.price_mono hc

end

variable {P : Pad}

namespace Pad

variable (P)

theorem entropy :
    P.paper.entropy = sn (P.rate * fun n => Real.log (Nat.card (P.W n))) := by
  rw [← P.mass_count_mul]
  exact congrArg _ (funext fun _ => log_card_fun ..)

end Pad

namespace Sheet

variable (S : Sheet T P.paper I)

theorem price_nonpos {f : ∀ n, I n → ℝ} (h : Cheap P.total f) : S.price f ≤ 0 := by
  obtain ⟨C, _, hc⟩ := h
  rw [← P.mass_mul_total C, ← S.price_plain]
  exact S.price_mono hc

theorem price_congr {f g : ∀ n, I n → ℝ}
    (h : Cheap P.total (fun n i => |f n i - g n i|)) :
    S.price f = S.price g := by
  apply le_antisymm <;> rw [← sub_nonpos, ← map_sub] <;> apply S.price_nonpos
  · exact h.of_le (fun _ _ => le_abs_self _)
  · exact h.of_le (fun n i => (le_abs_self (g n i - f n i)).trans (abs_sub_comm ..).le)

/-- Value of per-word quantity (normalized at single-word rate). -/
def value : (∀ n, I n → ℝ) →+ H where
  toFun f := S.price (fun n i => P.count n * f n i)
  map_zero' := by simp only [Pi.zero_apply, mul_zero]; exact map_zero S.price
  map_add' f g := by
    rw [← map_add]
    exact congrArg _ (funext fun _ => funext fun _ => mul_add ..)

theorem value_mono : Monotone S.value :=
  fun _ _ h => S.price_mono (fun n i => mul_le_mul_of_nonneg_left (h n i) (P.count_pos n).le)

theorem value_plain (b : ℕ → ℝ) : S.value (plain b) = sn (P.rate * b) :=
  (S.price_plain _).trans (P.mass_count_mul b)

theorem value_nonpos {f : ∀ n, I n → ℝ} (h : Cheap P.unit f) : S.value f ≤ 0 :=
  S.price_nonpos h.total

end Sheet

namespace Sheet

variable (S : Sheet T P.paper I)

/-- Visible level of a body. -/
def level (A : Pack P I) : H := S.value fun n i => covol (A n i)

theorem level_blanket (R : Kernel P) : S.level (blanket R) = weight R :=
  S.value_plain (fun n => covol (Body.subgroup (R n)))

theorem level_nonneg (A : Pack P I) : 0 ≤ S.level A := by
  rw [← map_zero S.value]
  refine S.value_mono (fun n i => sub_nonneg.mpr ?_)
  rw [← Body.vol_top]
  exact Body.vol_mono le_top

theorem level_antitone : Antitone S.level :=
  fun _ _ h => S.value_mono (fun n i => sub_le_sub_left (Body.vol_mono (h n i)) _)

theorem level_zero : S.level 0 = P.paper.entropy := by
  rw [level, P.entropy, ← S.value_plain]
  apply congrArg
  ext
  simp [plain, covol, Body.vol_zero]

theorem level_add (A B : Pack P I) :
    S.level (A+B) = S.level B - S.value (fun n i => (A n i).drift (B n i)) := by
  rw [level, level, ← map_sub]
  apply congrArg
  ext
  simp only [covol, Body.drift, Pi.add_apply, Pi.sub_apply]; ring

theorem level_eq (A : Pack P I) :
    S.level A = S.price (fun n i => covol (copies A n i)) := by
  refine congrArg S.price (funext fun n => funext fun i => ?_)
  change P.count n * covol (A n i) = _
  change _ = Real.log (Nat.card (P.κ n → P.W n)) - (copies A n i).vol
  rw [log_card_fun, copies, Body.vol_copies, ← mul_sub]
  rfl

theorem price_mass {r : Read P.paper I} {A : Pack P I} (h : Hides r A) :
    S.price (fun n i => (r n i).part.mass) = S.level A := by
  rw [S.level_eq A]
  refine S.price_congr (h.cost.of_le (fun n i => ?_))
  rw [covol, ← (r n i).mass_add_hidden, abs_sub_comm, add_sub_assoc, add_sub_cancel_left]
  exact Reading.abs_hidden_sub_le ..

theorem pos_diag {A : Pack P I} (h : Good A) :
    S.pos A ⬝ S.pos A = S.level A := by
  rw [← S.price_mass h.hides]
  exact S.pair_price (budget_lit _) (budget_lit _) (fun _ _ m => m.book.pairing_of_le le_rfl)

theorem flag_diag (R : Kernel P) : S.flag R ⬝ S.flag R = weight R :=
  (S.pos_diag (good_pack (plain R))).trans (S.level_blanket R)

theorem bd_flag {R : Kernel P} (h : Limited (weight R)) : Bd (S.flag R) := by
  rwa [bd_iff, S.flag_diag]

theorem bd_pos (hp : Modest P.paper) (A : Pack P I) : Bd (S.pos A) :=
  S.bd_ev hp (budget_lit _)

theorem bd_neg (hp : Modest P.paper) (A : Pack P I) : Bd (S.neg A) :=
  S.bd_ev hp (budget_dark _)

end Sheet

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
