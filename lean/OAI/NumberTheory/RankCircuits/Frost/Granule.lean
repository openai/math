module

public import OAI.NumberTheory.RankCircuits.Frost.Shard
public import OAI.NumberTheory.RankCircuits.Rectangle.Tin

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Frost

open DeskTheory
open scoped NumberField

variable {K : Type} [Field K] [NumberField K] {S : Scene}
variable {P : Setup K S} {α β A B : Type}

open Real Square

def chunk (m : ℕ) (b : ℝ) (n : ℤ) : ZMod (Tin.side (b-log m)) :=
  (n / (m:ℤ) : ℤ)

lemma chunk_sep {m : ℕ} (hm : 0 < m) {b : ℝ} {i j : ℤ}
    (d : |(i : ℝ) - j| < exp b) (e : chunk m b i = chunk m b j)
    (h : (i : ZMod m) = j) : i = j := by
  have p : (0 : ℝ) < m := Nat.cast_pos.mpr hm
  have eq : i % m = j % m := (ZMod.intCast_eq_intCast_iff ..).mp h
  have step : i - j = (i/m - j/m) * (m:ℤ) := by
    linarith [Int.emod_add_mul_ediv i m, Int.emod_add_mul_ediv j m]
  have dv : |((i/m : ℤ) : ℝ) - (j/m : ℤ)| < exp (b-log m) := by
    rw [exp_sub, exp_log p, lt_div_iff₀ p, ← abs_of_pos p, ← abs_mul]
    have this := congrArg (fun n : ℤ => (n:ℝ)) step
    push_cast at this
    rwa [← this]
  rw [Tin.mod_inj (dv.trans_le (Tin.side_lo _)) e] at step
  simpa [sub_eq_zero] using step

lemma log_side_fine {w g : ℝ} (h : g ≤ w) : log (Tin.side w) ≤ w + exp (-g) := by
  rw [log_le_iff_le_exp (Nat.cast_pos.mpr (Tin.side_pos _)),exp_add]
  apply (Tin.side_hi w).le.trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (exp_pos w).le)
  rw [mul_add,mul_one,add_comm _ (exp w),← exp_add]
  gcongr
  exact one_le_exp_iff.mpr (by linarith)

variable [Grading P]

lemma range_size [Finite A] (x : Desk P α) (f : α → A) : x.H f ≤ log (Nat.card A) := by
  have := x.finite
  have := x.nonempty
  exact (x.H_le f).trans (log_le_log (Nat.cast_pos.mpr Nat.card_pos)
    (Nat.cast_le.mpr (Nat.card_le_card_of_injective _ Subtype.val_injective)))

lemma chunk_cost [Finite β] (x : Desk P α) {w g : ℝ} (m : ℕ) (h : g ≤ w-log m)
    (f : α → β → ℤ) :
    x.H (fun a i => chunk m (w+exp (-g)) (f a i))
      ≤ Nat.card β * (w-log m + 2*exp (-g)) := by
  apply (range_size ..).trans
  rw [Nat.card_fun, Nat.card_zmod,Nat.cast_pow,log_pow]
  gcongr
  exact (log_side_fine (g := g) (by linarith [exp_pos (-g)])).trans_eq (by ring)

open Flow (Test)

lemma exact_sequence (x : Desk P α) (v : Option P.flow.V)
    {h : ℝ} (hh : 0 ≤ h)
    {I : Type} [Fintype I] (f : α → A) (g : α → B) (r : I → α → β) {q : ℝ}
    (det : ∀ a b, g a = g b → (∀ i, r i a = r i b) → f a = f b)
    (cost : ∀ i t,
      x.ctx.Q v 0 (t + Test.exact h (r i)) ≤ x.ctx.Q v 0 t + q) :
    x.ctx.Q v 0 (Test.exact h f) ≤ h*x.H g + Nat.card I*q := by
  classical
  have series (s : Finset I) :
      x.ctx.Q v 0 (Test.exact h g + ∑ i ∈ s, Test.exact h (r i)) ≤ h*x.H g + s.card*q := by
    induction s using Finset.induction_on with
    | empty => simpa using Flow.Laws.aligned x.ctx v h hh g
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, add_comm _ (∑ _ ∈ s, _), ← add_assoc,
        Finset.card_insert_of_notMem hi,Nat.cast_add, Nat.cast_one, add_mul, one_mul,
        ← add_assoc _ (_ * q)]
      exact (cost ..).trans (add_le_add ih le_rfl)
  rw [Nat.card_eq_fintype_card,← Finset.card_univ]
  refine (x.ctx.Q_mono _ _ (Test.exact_le.mpr ?_)).trans (series _)
  intro a b e
  refine det a b ?_ ?_
  · exact Test.exact_le.mp Test.fst_le e
  · intro i
    exact Test.exact_le.mp ((Test.le_sum (T := fun i => Test.exact h (r i)) (Finset.mem_univ i)).trans Test.snd_le) e

end OAI.NumberTheory.RankCircuits.Frost
