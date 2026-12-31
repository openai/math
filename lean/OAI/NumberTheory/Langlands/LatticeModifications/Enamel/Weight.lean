module

public import OAI.NumberTheory.Langlands.LatticeModifications.Enamel.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Touchdown.Budget

/-!
# Word budget
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enamel

open Supply Easel Finset

variable {S : Scheme} {d : Draft} {T : Tray} {A : Tokens}

-- Nominal absolute width equals nominal width + debit. On the
-- other hand actual load = actual net + (fan + 1) × debit.
private def faceValue (S : Scheme) (A : Tokens) : ℚ :=
  ∑ t ∈ A, |t.width S.col|

namespace Fine

variable (f : Fine S d T)
include f

private lemma cash (a : A ⊆ T.kit.tokens) :
    faceValue S A = A.width S.col + S.debit (S.dust d A) := by
  rw [Tokens.width, Scheme.debit_eq, ← sum_add_distrib]
  refine sum_congr rfl ?_
  intro t ht
  cases e : t.kind with
  | step _ =>
    rw [f.legible.step_width (a ht) e, abs_of_pos (mesh_pos _)]
    simp [Scheme.brush, e, Pigment.debit]
  | mark _ _ =>
    simp [Token.width, Scheme.brush, e, Pigment.debit]
  | dust _ =>
    rw [f.legible.width_dust (a ht) e]
    norm_num [Scheme.brush, e, f.literal _ (a ht), Scheme.literal_debit]

private lemma weigh (a : A ⊆ T.kit.tokens) :
    load S d A = net S d A + (S.fan.val + 1) * S.debit (S.dust d A) := by
  rw [load, net, ← f.debit_eq a]
  simp only [div_eq_mul_inv, ← sum_mul]
  field_simp
  ring

private lemma bound (a : A ⊆ T.kit.tokens) :
    faceValue S A ≤ load S d A ∧
    load S d A ≤ (1 + 2 * S.fan.val) * faceValue S A + 1 := by
  obtain ⟨lo, hi⟩ := f.receipt.width A a
  have i := f.cash a
  obtain ⟨w, v⟩ := abs_le.mp (show |A.width S.col| ≤ faceValue S A from
    abs_sum_le_sum_abs _ _)
  have fan : (0 : ℚ) ≤ S.fan.val := by positivity
  rw [f.weigh a]
  constructor
  · have debt : 0 ≤ S.debit (S.dust d A) := by linarith only [i, v]
    linarith only [i, lo, mul_nonneg fan debt]
  · have z : S.debit (S.dust d A) ≤ 2 * faceValue S A := by linarith only [i, w]
    linarith only [i, hi, mesh_le_one d.n, mul_le_mul_of_nonneg_left z fan]

open Touchdown

private lemma value (a : A ⊆ T.kit.tokens) : fee A = (faceValue S A : ℝ) := by
  rw [faceValue, Rat.cast_sum]
  refine sum_congr rfl ?_
  intro t ht
  cases e : t.kind with
  | step _ =>
    rw [f.legible.step_width (a ht) e, abs_of_pos (mesh_pos _)]
    simp [cost, e, f.legible.n (a ht)]
  | mark _ _ =>
    simp [Token.width, cost, e]
  | dust _ =>
    rw [f.legible.width_dust (a ht) e]
    simp [cost, e]

lemma price (a : A ⊆ T.kit.tokens) :
    0 ≤ (load S d A : ℝ) ∧
    (load S d A : ℝ) ≤ (1 + 2 * S.fan.val) * fee A + 1 ∧
    fee A ≤ 1 * (load S d A : ℝ) + 0 := by
  rw [f.value a, one_mul, add_zero]
  obtain ⟨lo, hi⟩ := f.bound a
  exact ⟨Rat.cast_nonneg.mpr (load_nonneg _ _ _), by exact_mod_cast hi, Rat.cast_le.mpr lo⟩

end Fine
end OAI.NumberTheory.Langlands.LatticeModifications.Enamel
