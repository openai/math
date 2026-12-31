module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Jordan.Pack
public import OAI.NumberTheory.Langlands.Hide
public import OAI.NumberTheory.Langlands.Book.Book
public import OAI.NumberTheory.Langlands.PagesOverlap
import Mathlib.Tactic.LinearCombination

/-!
# Positive and negative body points

If readings hide the prescribed bodies cheaply, their points at evaluation
are insensitive (up to Near) both to the choice of reading and to changing
to similar bodies.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Jordan

open Combinatorics.Langlands

theorem sn_const_mul (c : ℝ) (f : ℕ → ℝ) :
    sn (fun n => c * f n) = U.std c * sn f := by
  change U.snap (U.std c * U.cls f) = _
  rw [mul_comm, U.snap_mul_std, mul_comm]
  rfl

theorem Paper.mass_const_mul (Q : Paper) (c : ℝ) (f : ℕ → ℝ) :
    Q.mass (fun n => c * f n) = U.std c * Q.mass f := by
  unfold Paper.mass
  rw [← sn_const_mul]
  exact congrArg _ (funext fun _ => mul_left_comm ..)

variable {I J : Tags}

namespace Pad

variable (P : Pad)

theorem mass_count_mul (f : ℕ → ℝ) :
    P.paper.mass (fun n => P.count n * f n) = sn (P.rate * f) := by
  refine congrArg sn (funext fun n => ?_)
  change P.rate n / P.count n * (P.count n * f n) = _
  rw [← mul_assoc, div_mul_cancel₀ _ (P.count_pos n).ne']
  rfl

theorem mass_total : P.paper.mass P.total.cost = 0 :=
  (P.mass_count_mul _).trans P.unit_zero

theorem mass_mul_total (c : ℝ) :
    P.paper.mass (fun n => c * P.total.cost n) = 0 := by
  rw [Paper.mass_const_mul, mass_total, mul_zero]

theorem total_iff (f : ∀ n, I n → ℝ) :
    Cheap P.total (fun n i => P.count n * f n i) ↔ Cheap P.unit f := by
  apply exists_congr
  intro C
  refine and_congr_right (fun _ => forall_congr' fun n => forall_congr' fun i => ?_)
  change P.count n * f n i ≤ C * (P.count n * P.unit.cost n) ↔ _
  rw [mul_left_comm C, mul_le_mul_iff_right₀ (P.count_pos n)]

theorem digit_total (n) : digitLoss (P.paper.Ω n) ≤ P.total.cost n :=
  (P.digit n).trans (le_mul_of_one_le_right (P.count_pos n).le (P.unit.one_le n))

theorem cheap_digit : Cheap P.total (fun n (_ : I n) => digitLoss (P.paper.Ω n)) :=
  (Cheap.self P.total).of_le (fun n _ => P.digit_total n)

end Pad

theorem Cheap.total {P : Pad} {f : ∀ n, I n → ℝ} (h : Cheap P.unit f) :
    Cheap P.total (fun n i => P.count n * f n i) :=
  (P.total_iff f).mpr h

variable {P : Pad} {T V : Tube.{0}}

theorem cheap_err_copies (A : Pack P I) :
    Cheap P.total (fun n i => (copies A n i).err) ↔ Good A := by
  simp only [copies, Body.err_copies]
  exact P.total_iff _

theorem Good.cheap_copies {A : Pack P I} (ha : Good A) :
    Cheap P.total (fun n i => (copies A n i).err) :=
  (cheap_err_copies A).mpr ha

theorem cheap_gap_copies (A B : Pack P I) :
    Cheap P.total (fun n i => (copies A n i).gap (copies B n i)) ↔ Similar A B := by
  simp only [copies, Body.gap_copies]
  exact P.total_iff _

variable {A B : Pack P I}

theorem Good.hides (ha : Good A) : Hides (scan A) A :=
  ((P.cheap_digit.add ha.cheap_copies).mul _ (packConst_pos 2).le).of_le
    (fun _ _ => TwoChainPages.hideCost_read P.pages _)

section

variable {Q : Paper}

theorem budget_lit (r : Read Q I) : Budgeted (lit r) := by
  refine ⟨1, fun n i => ?_⟩
  rw [lit, Reading.energy_point, one_mul, ← (r n i).mass_add_hidden]
  exact le_add_of_nonneg_right (r n i).hidden_nonneg

theorem budget_dark (r : Read Q I) : Budgeted (dark r) := by
  refine ⟨1, fun n i => ?_⟩
  rw [dark, Reading.energy_negPoint', one_mul, ← (r n i).mass_add_hidden]
  exact le_add_of_nonneg_left (log_nat_nonneg _)

end

namespace Hides

variable {r s : Read P.paper I}

theorem cost (h : Hides r A) :
    Cheap P.total (fun n i => (r n i).hideCost (copies A n i)) := h

theorem good (h : Hides r A) : Good A :=
  (cheap_err_copies A).mp (h.cost.of_le (fun _ _ => Reading.err_le_hideCost ..))

theorem trans (h : Hides r A) (k : Similar A B) : Hides r B :=
  (h.cost.add ((cheap_gap_copies ..).mpr k)).of_le
    (fun _ _ => Reading.hideCost_triangle ..)

theorem along (h : Hides r A) (f : Route J I) :
    Hides (along f r) (along f A) := h.cost.along f

private theorem dist (h : Hides r A) (k : Hides s A) :
    ∃ c : ℝ, ∀ n i (m : Model P.paper n),
      dist (m.book (r n i).point) (m.book (s n i).point) ^ 2 ≤
        m.book.rate * (c * P.total.cost n) := by
  obtain ⟨c, _, hc⟩ := ((Cheap.const 1).add (h.cost.add k.cost)).mul 200
  refine ⟨c, fun n i m => (m.sparse.dist_sq_hide _ _ (copies A n i)).trans ?_⟩
  rw [mul_comm 200, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hc n i) m.book.rate_nonneg

theorem near_lit (h : Hides r A) (k : Hides s A) (S : Sheet T P.paper I) :
    Near (S.ev (lit r)) (S.ev (lit s)) := by
  obtain ⟨c, hc⟩ := dist h k
  exact S.near (budget_lit _) (budget_lit _) (P.mass_mul_total c) hc

theorem near_dark (h : Hides r A) (k : Hides s A) (S : Sheet T P.paper I) :
    Near (S.ev (dark r)) (S.ev (dark s)) := by
  obtain ⟨c, hc⟩ := dist h k
  refine S.near (budget_dark _) (budget_dark _) (P.mass_mul_total c) (fun n i m => ?_)
  rw [dark, dark, Book.dist_negPoint]
  exact hc n i m

theorem pos (h : Hides r A) (S : Sheet T P.paper I) :
    Near (S.pos A) (S.ev (lit r)) :=
  h.good.hides.near_lit h S

theorem neg (h : Hides r A) (S : Sheet T P.paper I) :
    Near (S.neg A) (S.ev (dark r)) :=
  h.good.hides.near_dark h S

end Hides

theorem Similar.pos (h : Similar A B) (S : Sheet T P.paper I) :
    Near (S.pos A) (S.pos B) :=
  (h.right.hides.trans h.symm).pos S

theorem Similar.neg (h : Similar A B) (S : Sheet T P.paper I) :
    Near (S.neg A) (S.neg B) :=
  (h.right.hides.trans h.symm).neg S

namespace Sheet

variable {S : Sheet T P.paper I} {D : Sheet V P.paper I} {g : Beam T V}

theorem Copies.pos (h : S.Copies g D) (A : Pack P I) :
    Near (g (S.pos A)) (D.pos A) := h (budget_lit _)

theorem Copies.neg (h : S.Copies g D) (A : Pack P I) :
    Near (g (S.neg A)) (D.neg A) := h (budget_dark _)

variable {C : Sheet T P.paper J} {f : Route I J}

theorem Finer.pos (h : S.Finer C f) (A : Pack P J) :
    Near (C.pos A) (S.pos (along f A)) := h.near (budget_lit _)

theorem Finer.neg (h : S.Finer C f) (A : Pack P J) :
    Near (C.neg A) (S.neg (along f A)) := h.near (budget_dark _)

end Sheet

/-! Subgroup readings. -/

def kernel (R : Subpack P I) (n : ℕ) (i : I n) : AddSubgroup (P.paper.Ω n) where
  carrier := {x | ∀ k, x k ∈ R n i}
  zero_mem' _ := (R n i).zero_mem
  add_mem' hx hy k := (R n i).add_mem (hx k) (hy k)
  neg_mem' hx k := (R n i).neg_mem (hx k)

theorem copies_pack (R : Subpack P I) (n : ℕ) (i : I n) :
    copies (pack R) n i = Body.subgroup (kernel R n i) := rfl

/-- Subgroup reading on repetitions. -/
abbrev sense (R : Subpack P I) : Read P.paper I := scan (pack R)

theorem sense_coset (R : Subpack P I) (n : ℕ) (i : I n) :
    sense R n i = Reading.coset (kernel R n i) := by
  rw [sense, scan, copies_pack, Body.read_subgroup]

theorem sense_same (R : Subpack P I) (n : ℕ) (i : I n) (x y : P.paper.Ω n) :
    (sense R n i).part.same x y ↔ ∀ k, x k - y k ∈ R n i := by
  rw [sense_coset, Reading.coset_same]; rfl

theorem sense_antitone : Antitone (sense (P := P) (I := I)) := by
  intro R S h n i
  rw [sense_coset, sense_coset, Reading.coset_le]
  exact fun _ hx k => h n i (hx k)

theorem pack_bot : pack (⊥ : Subpack P I) = 0 := by
  funext _ _; exact Body.subgroup_bot

theorem pack_top : pack (⊤ : Subpack P I) = ⊤ := by
  funext _ _; exact Body.subgroup_top

theorem scan_zero : scan (0 : Pack P I) = ⊤ := by
  funext n i
  change ((0 : Body (P.W n)).copies (P.κ n)).read = ⊤
  rw [Body.copies_zero, Body.read_zero]

theorem scan_top : scan (⊤ : Pack P I) = ⊥ := by
  funext n i
  change ((⊤ : Body (P.W n)).copies (P.κ n)).read = ⊥
  rw [Body.copies_top, Body.read_top]

theorem Sheet.pos_top (S : Sheet T P.paper I) : Near (S.pos ⊤) 0 := by
  rw [Sheet.pos, scan_top]
  refine S.near_zero (budget_lit _) (fun n i m => ?_)
  change m.book (⊥ : Reading _).point = _
  rw [Reading.point_bot, Book.map_zero]

theorem Sheet.neg_zero (S : Sheet T P.paper I) : Near (S.neg 0) 0 := by
  rw [Sheet.neg, scan_zero]
  refine S.near_zero (budget_dark _) (fun n i m => ?_)
  change m.book (⊤ : Reading _).negPoint = _
  rw [Reading.negPoint_top, Book.map_zero]

end OAI.NumberTheory.Langlands.WeightMonodromy.Jordan
