module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Basic
import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Drift

/-!
# Paying for a phase query

Here and below we work at ghost temperature 1; no other temperature
is needed in the returned activation API.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval Alphabet

namespace MatrixAction

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]
  {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]

/-- Costs of `z` on `x` as the frequency list varies. -/
def paySet (x : A X) (z : X → ℂ) : Set ℝ :=
  {r | ∃ (Q : Type) (_ : Alphabet Q) (_ : Fintype Q) (_ : DecidableEq Q)
    (w : Q → ℂ), (∀ i, ‖w i‖ ≤ 1) ∧ T.fee x 1 w z = r}

/-- Price of a phase query at ghost temperature 1. -/
def pay (x : A X) (z : X → ℂ) : ℝ := sSup (T.paySet x z)

theorem fee_mem_paySet (x : A X) (z : X → ℂ) {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    T.fee x 1 w z ∈ T.paySet x z :=
  ⟨Q, inferInstance, inferInstance, inferInstance, w, hw, rfl⟩

theorem pay_le {x : A X} {z : X → ℂ} {b : ℝ}
    (h : ∀ {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      {w : Q → ℂ}, (∀ i, ‖w i‖ ≤ 1) → T.fee x 1 w z ≤ b) :
    T.pay x z ≤ b := by
  apply csSup_le
  · exact ⟨_, T.fee_mem_paySet x z (w := fun _ : Fin 2 => 0) (by simp)⟩
  rintro _ ⟨Q,_,_,_,_,hw,rfl⟩
  exact h hw

private theorem fee_unit_anchor {z : X → ℂ} {b : ℝ} (hz : ∀ a, ‖z a‖ ≤ b)
    (t : ℝ) {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    T.fee (A.anchor X t) t w z ≤ 2 * b := by
  have hb : 0 ≤ b := (norm_nonneg _).trans (hz Classical.ofNonempty)
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (show √2 ≤ 2 by norm_num) hb)
  apply T.fee_anchor_le
  intro a i
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [norm_mul]
  simpa using mul_le_mul (hw i) (hz a) (norm_nonneg _) zero_le_one

theorem pay_anchor_le {z : X → ℂ} {b : ℝ} (hz : ∀ a, ‖z a‖ ≤ b) :
    T.pay (A.anchor X 1) z ≤ 2 * b := T.pay_le fun hw => T.fee_unit_anchor hz 1 hw

theorem bddAbove_paySet (x : A X) (z : X → ℂ) :
    BddAbove (T.paySet x z) := by
  obtain ⟨b,hb⟩ := (Set.finite_range fun a => ‖z a‖).bddAbove
  refine ⟨2 * b + 2 * dist x (A.anchor X 1), ?_⟩
  rintro _ ⟨Q,_,_,_,w,hw,rfl⟩
  exact (T.fee_dist ..).trans (by gcongr; exact T.fee_unit_anchor (fun a => hb ⟨a, rfl⟩) 1 hw)

theorem fee_le_pay (x : A X) (z : X → ℂ) {w : Q → ℂ} (hw : ∀ i, ‖w i‖ ≤ 1) :
    T.fee x 1 w z ≤ T.pay x z :=
  le_csSup (T.bddAbove_paySet x z) (T.fee_mem_paySet x z hw)

variable (x x' : A X) (y : A Y) (z z' : X → ℂ)

theorem pay_nonneg : 0 ≤ T.pay x z :=
  (T.fee_nonneg ..).trans (T.fee_le_pay x z (w := fun _ : Fin 2 => 0) (by simp))

theorem pay_congr {x : A X} {y : A Y} {z : X → ℂ} {v : Y → ℂ}
    (h : ∀ {Q : Type} [Alphabet Q] [Fintype Q] [DecidableEq Q]
      (w : Q → ℂ), T.fee x 1 w z = T.fee y 1 w v) :
    T.pay x z = T.pay y v :=
  le_antisymm
    (T.pay_le fun hw => (h _).le.trans (T.fee_le_pay y v hw))
    (T.pay_le fun hw => (h _).ge.trans (T.fee_le_pay x z hw))

theorem pay_run (e : X ≃ Y) (z : Y → ℂ) :
    T.pay (run e x) z = T.pay x (fun a => z (e a)) :=
  T.pay_congr fun w => T.fee_run e x _ w z

theorem pay_left : T.pay (x ⊠ y) (fun p => z p.1) = T.pay x z :=
  T.pay_congr fun w => T.fee_spectator x y _ w z

theorem pay_right (v : Y → ℂ) : T.pay (x ⊠ y) (fun p => v p.2) = T.pay y v :=
  T.pay_congr fun _ => T.fee_spectator' ..

@[simp] theorem pay_zero : T.pay x 0 = 0 :=
  le_antisymm (T.pay_le fun _ => (T.fee_zero ..).le) (T.pay_nonneg ..)

@[simp] theorem pay_neg : T.pay x (-z) = T.pay x z :=
  T.pay_congr fun _ => T.fee_neg ..

theorem pay_add : T.pay x (z + z') ≤ T.pay x z + T.pay x z' :=
  T.pay_le fun hw => (T.fee_add ..).trans (add_le_add (T.fee_le_pay x z hw) (T.fee_le_pay x z' hw))

theorem pay_sub : T.pay x (z - z') ≤ T.pay x z + T.pay x z' := by
  simpa only [sub_eq_add_neg, pay_neg] using T.pay_add x z (-z')

theorem pay_dist : T.pay x z ≤ T.pay x' z + 2 * dist x x' :=
  T.pay_le fun hw => (T.fee_dist x x' ..).trans (by gcongr; exact T.fee_le_pay _ _ hw)

theorem pay_chord (s : I) : T.pay (chord x x' s) z ≤ (1-s) * T.pay x z + s * T.pay x' z :=
  T.pay_le fun hw => (T.fee_chord ..).trans (add_le_add
    (mul_le_mul_of_nonneg_left (T.fee_le_pay x z hw) (sub_nonneg.mpr s.2.2))
    (mul_le_mul_of_nonneg_left (T.fee_le_pay x' z hw) s.2.1))

theorem pay_unit {c : ℂ} (h : ‖c‖ ≤ 1) : T.pay x (c • z) ≤ T.pay x z :=
  T.pay_le fun hw => by
    rw [fee_smul]
    refine T.fee_le_pay x z fun i => ?_
    rw [Pi.smul_apply, norm_smul]
    exact (mul_le_of_le_one_left (norm_nonneg _) h).trans (hw i)

theorem pay_nsmul (n : ℕ) : T.pay x (n • z) ≤ n * T.pay x z := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [succ_nsmul]
    exact (T.pay_add ..).trans (by simpa [Nat.cast_succ, add_mul] using ih)

theorem pay_smul (n : ℕ) {c : ℂ} (h : ‖c‖ ≤ n) :
    T.pay x (c • z) ≤ n * T.pay x z := by
  by_cases hn : n = 0
  · simp [hn] at h; simp [hn,h]
  rw [show c • z = n • ((c / n) • z) by rw [← Nat.cast_smul_eq_nsmul ℂ, smul_smul,
    mul_div_cancel₀ _ (by exact_mod_cast hn)]]
  exact (T.pay_nsmul ..).trans (mul_le_mul_of_nonneg_left (T.pay_unit x z (by
    rw [norm_div, Complex.norm_natCast]; exact (div_le_one (by positivity)).mpr h)) (by positivity))

end MatrixAction
end OAI.NumberTheory.Transcendence.Schanuel
