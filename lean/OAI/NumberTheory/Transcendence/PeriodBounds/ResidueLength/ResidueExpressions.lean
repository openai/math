module

public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.ResidueSeparation
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ResidueExpressions

/-!
# Literal pots for residue preparation

Syntax of the explicit formula `process` for *Arithmetic estimates* §K2.3; fractions,
temperatures and shapes can all be fixed before looking at the label
groups. Subexpressions narrow by `Pot.narrow` (with `width_output`).
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Porridge

open Tray OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped unitInterval

def stir (v : ResidueForm) (J : ℝ) : ℕ → ResidueForm
  | 0 => v
  | m+1 => .seg (part (m+1))
      (.perm (.tensor (stir v J m) (.tile J)))
      (.perm (.tensor v (.tile J)))

def form (t : I) (a h J : ℝ) (m : ℕ) : ResidueForm :=
  let c r := ResidueForm.tensor (.tile r) (.tile J)
  let d r := ResidueForm.tensor (.tile J) (c r)
  let v := ResidueForm.seg t (.seg t (.perm .src) (c (a+J))) (c (h+J-a))
  stir (.perm (.seg t (.seg t (.perm v) (d (a+J))) (d (h+J-a)))) J m

lemma temp_stir (v : ResidueForm) {J u : ℝ} (h : v.temp ≤ u) (c : J ≤ u) (m : ℕ) :
    (stir v J m).temp ≤ u := by
  have : 0 ≤ u := v.temp_nonneg.trans h
  induction m with
  | zero => exact h
  | succ m ih => simp [stir, *]

lemma temp_form (t : I) {a h J : ℝ} (hh : 0 ≤ h) (ha : h ≤ a) (hj : a ≤ J) (m : ℕ) :
    (form t a h J m).temp ≤ J + a := by
  have a0 := hh.trans ha
  have u0 := add_nonneg (a0.trans hj) a0
  have c := le_add_of_nonneg_right (a := J) a0
  have h1 : a + J ≤ J + a := le_of_eq (add_comm ..)
  have h2 : h + J - a ≤ J + a := by linarith
  refine temp_stir _ ?_ c m
  simp only [ResidueForm.temp, max_le_iff, u0, c, h1, h2, and_self]

variable [Digit] {X Q K Y R : Type} [Alphabet X] [Alphabet Q]
  [Alphabet K] [Alphabet Y] [Alphabet R]

def mix (v : Pot X (Y × R)) (J : ℝ) : (m : ℕ) → Pot X (Y × slots R m)
  | 0 => v
  | m+1 =>
    .seg (part (m+1))
      (.perm (insertG Y R (slots R m)) (.tensor (mix v J m) (.tile R J)))
      (.perm (@assocG _ _ Y R (slots R m)) (.tensor v (.tile _ J)))

lemma mix_form (v : Pot X (Y × R)) (J : ℝ) (m : ℕ) :
    (mix v J m).form = stir v.form J m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mix, stir, Pot.form]
    simp [ih]

variable (e : X ≃ Q × K) (d : K ≃ Y × R) (t : I)

def pot (e : X ≃ Q × K) (d : K ≃ Y × R) (t : I) (a h J : ℝ) (m : ℕ) : Pot X (Y × slots (Q × R) m) :=
  let c r := Pot.tensor (Z := X) (.tile Q r) (.tile K J)
  let f r := Pot.tensor (Z := X) (.tile Q J) (.tensor (.tile Y r) (.tile R J))
  let v := Pot.seg t (.seg t (.perm e .src) (c (a+J))) (c (h+J-a))
  mix (.perm (Glow.turn Q Y R)
    (.seg t (.seg t (.perm (idG ⨷ d : Q ◇ K ⇝ Q ◇ (Y × R)) v) (f (a+J))) (f (h+J-a)))) J m

lemma pot_form (a h J : ℝ) (m : ℕ) :
    (pot e d t a h J m).form = form t a h J m := by
  simp [pot, form, mix_form]

variable [Arena.Facts] {A : Arena} (G : Glow A)

lemma mix_eval (v : Pot X (Y × R)) {J : ℝ} (hj : 0 ≤ J) (m : ℕ) (p : G X) :
    (mix v J m).eval G p =
      mean (X := Y) (G.tile R J) (v.eval G p) m := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [mix, mean, Pot.eval]
    simp only [Pot.eval, ih, max_eq_left hj, column_tile R G hj]

lemma pot_eval {a h J : ℝ} (hh : 0 ≤ h) (ha : h ≤ a) (hj : a ≤ J) (m : ℕ) (p : G X) :
    (pot e d t a h J m).eval G p = G.process e d t a h J m p := by
  have jp := hh.trans (ha.trans hj)
  simp only [pot, mix_eval G _ jp, Pot.eval,
    max_eq_left jp, max_eq_left (add_nonneg (hh.trans ha) jp),
    max_eq_left (show 0 ≤ h + J - a by linarith)]
  rfl

omit [Arena.Facts] [Alphabet X] in
include e d in
lemma width_output (m : ℕ) :
    width (Y × slots (Q × R) m) ≤ (m + 1:ℝ) * width X := by
  rw [width_prod, width_slots, width_prod, width_congr e, width_prod, width_congr d,
    width_prod]
  linear_combination (m : ℝ) * width_nonneg Y

end OAI.NumberTheory.Transcendence.PeriodBounds.Porridge
