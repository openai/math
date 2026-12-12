module

public import OAI.NumberTheory.Transcendence.Schanuel.MatrixAction.Carry

/-!
# Finite decoder inequalities

Via carries, the criterion applies even for highly nonlinear tests.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Schanuel

open StateSpace Circuit CAT
open scoped unitInterval NNReal Alphabet

namespace MatrixAction

open DigitPhase

variable {A : StateSpace} {k C₀ : ℝ} (T : MatrixAction A k C₀)
  {X : Type} [Alphabet X] {Y : Type} [Alphabet Y]

variable {n : ℕ} (s : Bool)

private theorem pay_color_sub (f g : X → Line n) {x : A X} (hx : Lower 0 x) :
    T.pay x (fun a => color s (f a - g a)) ≤
      T.pay x (color s ∘ f) + T.pay x (color s ∘ g) + carryPrice 6 := by
  let z := color s ∘ f - color s ∘ g
  let w := fun a => color s (f a - g a)
  change T.pay x w ≤ _
  rw [show w = z + (w-z) by abel]
  refine (T.pay_add ..).trans (add_le_add (T.pay_sub ..)
    (T.pay_carry hx (fun a => color_sub_mem ..) (fun a => ?_)))
  calc
    ‖(w-z) a‖ ≤ ‖w a‖ + ‖z a‖ := norm_sub_le ..
    _ ≤ 2+(2+2) := add_le_add (color_le ..)
      ((norm_sub_le ..).trans (add_le_add (color_le ..) (color_le ..)))
    _ = 6 := by norm_num

/-- The quotient-reading cost comparison. -/
structure Decoding (f : X → Line n) (x : A X) (y z : A (Line n)) : Prop where
  lower : Lower 0 z
  upper (hy : Upper 1 y) : Upper 1 z
  length : A.length z = A.length y - defect f x y
  pay : T.pay z (color s) ≤ T.pay y (color s) + T.pay x (color s ∘ f) + carryPrice 6

variable [StateSpace.Facts]

theorem decode (f : X → Line n) {x : A X} {y : A (Line n)}
    (hx : Lower 0 x) (hy : Lower 0 y) :
    ∃ z, T.Decoding s f x y z := by
  let e := mixQuot (fun a => -f a)
  have he (p) : (e p).1 = p.2 - f p.1 := by simp [e, sub_eq_add_neg, add_comm]
  refine ⟨gradeQuotient e (x ⊠ y), Lower.gradeQuotient (hx.pack hy) _, upper_gradeQuotient_mix _ _, ?_, ?_⟩
  · rw [gradeQuotient_length, funext he, defect]; ring
  · refine (T.peel.q ..).trans ?_
    simp_rw [he]
    exact (T.pay_color_sub s _ _ (hx.pack hy)).trans_eq
      (congrArg₂ (· + ·) (congrArg₂ (· + ·) (T.pay_right ..) (T.pay_left _ _ (color s ∘ f))) rfl)

/-- A small-defect shear decodes the query, by displacement. -/
theorem pay_read (f : X → Line n) {x : A X} {y : A (Line n)}
    (hx : Lower 0 x) (hy : Lower 0 y) :
    T.pay x (color s ∘ f) ≤
      2 * T.pay y (color s) + 2 * displacement f x y + carryPrice 6 := by
  let g : X × Line n → Line n := Prod.snd
  let e := shear f
  let z := color s ∘ g
  have h₁ : T.pay (x ⊠ y) z = T.pay y (color s) := T.pay_right ..
  have h₂ : T.pay (x ⊠ y) (color s ∘ (g ∘ e)) ≤ T.pay y (color s) + 2 * displacement f x y := by
    rw [← h₁, ← Function.comp_assoc, Function.comp_def, ← T.pay_run]
    exact T.pay_dist (run e _) (x ⊠ y) z
  rw [← T.pay_left x y]
  rw [show (fun p => (color s ∘ f) p.1) = fun p => color s (g p - (g ∘ e) p)
    from funext fun p => congrArg (color s) (sub_sub_cancel p.2 (f p.1)).symm]
  exact (T.pay_color_sub s _ _ (hx.pack hy)).trans (add_le_add
    ((add_le_add h₁.le h₂).trans_eq (by rw [← add_assoc, ← two_mul])) le_rfl)

/-- Low band spark certificate with bound B. -/
structure Lit (B : ℝ) (x : A (Line n)) : Prop where
  caps : Caps 0 1 x
  pay : T.pay x (color s) ≤ B
  length : A.length x ≤ Real.log k + B

variable {s T} {B : ℝ}

theorem Lit.dist_sq {x : A (Line n)} (h : T.Lit s B x) :
    dist x (A.anchor _ 0)^2 ≤ Real.log k + B :=
  (show _ ≤ A.length x from by simpa using h.caps.dist_lower).trans h.length

theorem Lit.defect_le {y : A (Line n)} (h : T.Lit s B y) (hn : slots (Real.log k) ≤ n)
    (f : X → Line n) {x : A X} (hx : Lower 0 x) :
    defect f x y ≤
      B + 10 + √(Real.log k) * (T.pay x (color s ∘ f) + (B + carryPrice 6 + 10)) := by
  obtain ⟨z,hz⟩ := T.decode s f hx h.caps.lower
  have hg := (T.peel.color_gain hn s hz.lower).length
  rw [hz.length] at hg
  calc
    defect f x y ≤ B + 10 + √(Real.log k) * (T.pay z (color s) + 10) := by
      linarith only [hg, h.length]
    _ ≤ _ := add_le_add le_rfl (mul_le_mul_of_nonneg_left
      (by linarith only [hz.pay, h.pay]) (Real.sqrt_nonneg _))

variable (T s)

theorem extremalLow_near (n : ℕ) :
    Caps 0 1 (T.extremalLow s n) ∧ ∀ y : A (Line n), Caps 0 1 y →
      T.tariff s (T.extremalLow s n) ≤ T.tariff s y + 1 := by
  unfold extremalLow
  split
  · rename_i h
    exact h.choose_spec
  · rename_i h
    exfalso; apply h
    let S := T.tariff s '' {x : A (Line n) | Caps 0 1 x}
    have hb : BddBelow S := by
      refine ⟨0, ?_⟩
      rintro _ ⟨x,_,rfl⟩
      exact (T.pay_nonneg ..).trans (le_max_left ..)
    have hn : S.Nonempty := ⟨_,A.anchor _ 0,caps_anchor A le_rfl zero_le_one,rfl⟩
    obtain ⟨_,⟨x,hx,rfl⟩,h⟩ := exists_lt_of_csInf_lt hn (lt_add_one _)
    exact ⟨x,hx,fun y hy => h.le.trans (add_le_add (csInf_le hb ⟨y,hy,rfl⟩) le_rfl)⟩

/-- Bound for the soft-capped optimizer from a lower-only test state. -/
theorem extremalLow_lit {x : A (Line n)} (hx : Lower 0 x)
    (hp : T.pay x (color s) ≤ B)
    (hl : A.length x ≤ Real.log k + B)
    {C : ℝ} (h₁ : B + 1 ≤ C) (h₂ : 4 + B + carryPrice 6 + 1 ≤ C) :
    T.Lit s C (T.extremalLow s n) := by
  have hy : Caps 0 1 (A.anchor (Line n) 1) := caps_anchor A zero_le_one le_rfl
  obtain ⟨z,hz⟩ := T.decode s id hx hy.lower
  have hz₁ : T.pay z (color s) ≤ C - 1 := by
    refine hz.pay.trans ?_
    rw [Function.comp_id]
    linarith only [h₂, hp, T.pay_anchor_le (color_le s (n := n))]
  have hz₂ : A.length z - Real.log k ≤ C - 1 := by
    have he := D_sub (A.anchor _ 1) x
    unfold D at he
    linarith only [hz.length, he, hl, h₁, defect_nonneg id (A.anchor _ 1) x]
  obtain ⟨hc,h⟩ := T.extremalLow_near s n
  have ht := (h z ⟨zero_le_one,hz.lower,hz.upper hy.upper⟩).trans
    ((add_le_add (max_le hz₁ hz₂) le_rfl).trans_eq (sub_add_cancel ..))
  obtain ⟨hp',hl'⟩ := max_le_iff.mp ht
  exact ⟨hc,hp',by linarith only [hl']⟩

variable {T s}

theorem spark_glint (hl : T.Lit s B (T.extremalLow s n)) (hi : ℕ) {m} (h : m = n + hi) :
    ExtremalBounds T s n hi h B (T.spark s n hi h) := by
  refine ⟨Lower.run (Lower.pack hl.caps.lower (caps_anchor A zero_le_one le_rfl).lower) _, ?_, ?_⟩
  · rw [spark, pay_run]
    simp_rw [tone_chart n hi h, Equiv.apply_symm_apply, ← color_eq]
    rw [pay_left _ _ _ (color s)]
    exact hl.pay
  · rw [spark, step, dist_run, dist_pack_right]
    exact hl.dist_sq

end MatrixAction

namespace DigitPhase

/-- Internal assembly node: availability of lowcost low activations. -/
class DecodingBounds : Prop where
  lit (C₀ : ℝ) :
    ∃ B : ℝ, 1 ≤ B ∧ ∀ {A k} (T : MatrixAction A k C₀) s lo,
      T.Lit s B (T.extremalLow s lo)

theorem Facts.of_estimates [StateSpace.Facts] [DecodingBounds] : Facts where
  spark_ok C₀ := by
    obtain ⟨B,hb,h⟩ := DecodingBounds.lit C₀
    exact ⟨B,hb,fun T s lo hi _ e => MatrixAction.spark_glint (h T s lo) hi e⟩
  dist_step_gain T := T.peel.one
  pair_gain T := T.peel.two

end DigitPhase

end OAI.NumberTheory.Transcendence.Schanuel
