module

public import OAI.Optimization.Langlands.Thermal.Dye
import OAI.NumberTheory.Langlands.Degree.HN
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Integrability and optimizers of heat
-/

@[expose] public section

noncomputable section

open MeasureTheory

namespace OAI.Optimization.Langlands.Thermal

namespace Climate

variable (C : Climate)

/-- A two-sided exponential. -/
def tent (z u v t : ℝ) : ℝ :=
  if t ≤ z then Real.exp (t / C.r) * u else Real.exp (-t / C.θ) * v

theorem tent_integrates (z u v : ℝ) :
    Integrable (C.tent z u v) ∧
    (∫ t, C.tent z u v t) =
      C.r * Real.exp (z / C.r) * u + C.θ * Real.exp (-z / C.θ) * v := by
  let f (t : ℝ) := Real.exp (C.r⁻¹ * t) * u
  let g (t : ℝ) := Real.exp (-C.θ⁻¹ * t) * v
  have hr := inv_pos.mpr C.rpos
  have hθ := neg_lt_zero.mpr (inv_pos.mpr C.θpos)
  have i : Integrable ((Set.Iic z).indicator f) :=
    (integrable_indicator_iff measurableSet_Iic).mpr
      ((integrableOn_exp_mul_Iic hr z).integrable.mul_const _)
  have j : Integrable ((Set.Ioi z).indicator g) :=
    (integrable_indicator_iff measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi hθ z).integrable.mul_const _)
  have h : C.tent z u v = fun t => (Set.Iic z).indicator f t + (Set.Ioi z).indicator g t := by
    ext t
    rcases le_or_gt t z with e | e
    · simp [tent, e, e.not_gt, f, div_eq_inv_mul]
    · simp [tent, e, e.not_ge, g, div_eq_inv_mul]
  rw [h]
  refine ⟨i.add j, ?_⟩
  rw [integral_add i j, integral_indicator measurableSet_Iic, integral_indicator measurableSet_Ioi]
  unfold f g
  rw [integral_mul_const, integral_mul_const, integral_exp_mul_Iic hr, integral_exp_mul_Ioi hθ]
  simp only [div_eq_inv_mul, inv_neg, inv_inv, neg_mul, mul_neg, neg_neg]

def cross (x y t : ℝ) : ℝ :=
  min (Real.exp (t / C.r) * Real.exp (-x / C.r))
      (Real.exp (-t / C.θ) * Real.exp (y / C.θ))

theorem cross_integrates (x y : ℝ) :
    Integrable (C.cross x y) ∧ (∫ t, C.cross x y t) = Real.exp (y - x) := by
  let z := C.θ * x + C.r * y
  have h : Real.exp (z / C.r) * Real.exp (-x / C.r) = Real.exp (y - x) := by
    rw [← Real.exp_add, ← add_div, show (z + -x) / C.r = y - x from
      (div_eq_iff C.rpos.ne').mpr (by dsimp [z]; linear_combination x * C.θr)]
  have j : Real.exp (-z / C.θ) * Real.exp (y / C.θ) = Real.exp (y - x) := by
    rw [← Real.exp_add, ← add_div, show (-z + y) / C.θ = y - x from
      (div_eq_iff C.θpos.ne').mpr (by dsimp [z]; linear_combination -y * C.θr)]
  have e : C.cross x y = C.tent z (Real.exp (-x / C.r)) (Real.exp (y / C.θ)) := by
    ext t
    unfold cross tent
    have := C.rpos
    have := C.θpos
    split_ifs with ht
    · apply min_eq_left
      refine (le_trans ?_ (h.trans j.symm).le).trans ?_ <;> gcongr
    · apply min_eq_right
      have := le_of_not_ge ht
      refine (le_trans ?_ (j.trans h.symm).le).trans ?_ <;> gcongr
  rw [e]
  refine ⟨(C.tent_integrates ..).1, ?_⟩
  rw [(C.tent_integrates ..).2, mul_assoc, h, mul_assoc, j, ← add_mul, add_comm C.r, C.θr, one_mul]

end Climate

namespace Legs

open NumberTheory.Langlands

variable {C : Climate} {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L]
variable (F : Legs C L)

@[simp] theorem price_bot (z : ℝ) : F.price z ⊥ = Real.exp (-z / C.θ) * F.out ⊤ := by
  simp [price]

omit [CutOK L] in
@[simp] theorem price_top (z : ℝ) : F.price z ⊤ = Real.exp (z / C.r) * F.μ none ⊤ := by
  simp [price]

theorem price_nonneg (z : ℝ) (x : L) : 0 ≤ F.price z x :=
  add_nonneg (mul_nonneg (Real.exp_pos _).le (F.μ_nonneg ..))
    (mul_nonneg (Real.exp_pos _).le (sub_nonneg.mpr (F.out_mono le_top)))

theorem price_sub (z : ℝ) (x y : L) :
    F.price z (x ⊔ y) + F.price z (x ⊓ y) ≤ F.price z x + F.price z y := by
  unfold price
  linear_combination Real.exp (z / C.r) * F.μ_sub x y + Real.exp (-z / C.θ) * F.out_super x y

theorem price_bdd (z : ℝ) : BddBelow (Set.range (F.price z)) :=
  ⟨0, by rintro _ ⟨x, rfl⟩; exact F.price_nonneg ..⟩

theorem low_nonneg (z : ℝ) : 0 ≤ F.low z := le_ciInf (F.price_nonneg z)

theorem low_le (z : ℝ) (x : L) : F.low z ≤ F.price z x :=
  ciInf_le (F.price_bdd z) x

theorem low_le_tent (z t : ℝ) :
    F.low t ≤ C.tent z (F.μ none ⊤) (F.out ⊤) t := by
  unfold Climate.tent
  split_ifs
  · exact (F.low_le t ⊤).trans_eq (F.price_top t)
  · exact (F.low_le t ⊥).trans_eq (F.price_bot t)

theorem integrable_low : Integrable F.low := by
  have u : UpperSemicontinuous F.low :=
    upperSemicontinuous_ciInf (f := fun x z => F.price z x) F.price_bdd
      (fun x => (by unfold price; fun_prop : Continuous _).upperSemicontinuous)
  exact (C.tent_integrates 0 _ _).1.mono' u.measurable.aestronglyMeasurable
    (.of_forall fun z => by simpa [Real.norm_of_nonneg (F.low_nonneg z)] using F.low_le_tent 0 z)

theorem heat_nonneg : 0 ≤ F.heat := integral_nonneg F.low_nonneg

variable {F} {x y : L} {z t : ℝ}

theorem Wins.price_eq (h : F.Wins z x) : F.price z x = F.low z :=
  le_antisymm (le_ciInf h) (F.low_le z x)

theorem Wins.order (hx : F.Wins z x) (hy : F.Wins t y) (hz : z < t) : y ≤ x := by
  by_contra h
  have hμ : 0 < F.μ none y - F.μ none (x ⊓ y) :=
    sub_pos.mpr (F.μ_strict none (lt_of_le_not_ge inf_le_right
      (fun e => h (e.trans inf_le_left))))
  have r : Real.exp (z / C.r) < Real.exp (t / C.r) := by have := C.rpos; gcongr
  have θ : Real.exp (-t / C.θ) ≤ Real.exp (-z / C.θ) := by have := C.θpos; gcongr
  have p : F.price z (x ⊓ y) ≤ F.price z y := by
    linarith [hx (x ⊔ y), F.price_sub z x y]
  have q := hy (x ⊓ y)
  unfold price at p q
  linarith [mul_pos (sub_pos.mpr r) hμ, mul_nonneg (sub_nonneg.mpr θ)
    (sub_nonneg.mpr (F.out_mono (inf_le_right (a := x) (b := y))))]

variable (F)

theorem exists_wins (z : ℝ) : ∃ x, F.Wins z x := by
  let := Ranked.metricSpace L
  have cm (l) : Continuous (F.μ l) := mass_continuous _ (F.bounded _)
  have co : Continuous F.out := by
    unfold out
    simp only [Fintype.expect_eq_sum_div_card]
    exact (continuous_finsetSum _ (fun i _ => cm _)).div_const _
  have ct : Continuous (F.price z) :=
    (continuous_const.mul (cm _)).add (continuous_const.mul (continuous_const.sub co))
  let D : Degree L := {
    toFun := fun x => ↑(F.price z ⊥ - F.price z x)
    bot := by simp
    top_ne_bot := EReal.coe_ne_bot _
    bounded := ⟨F.price z ⊥, fun x =>
      EReal.coe_le_coe (sub_le_self _ (F.price_nonneg ..))⟩
    supermod := fun x y => by
      simp only [← EReal.coe_add, EReal.coe_le_coe_iff]
      linarith [F.price_sub z x y]
    usc := (continuous_coe_real_ereal.comp (continuous_const.sub ct)).upperSemicontinuous }
  obtain ⟨x, hx⟩ := D.exists_isOpt 0
  refine ⟨x, fun y => ?_⟩
  have p := (D.net_le_profit 0 y).trans hx.ge
  simp only [Degree.net, zero_mul, EReal.coe_zero, sub_zero] at p
  change (↑(F.price z ⊥ - F.price z y) : EReal) ≤ ↑(F.price z ⊥ - F.price z x) at p
  linarith [EReal.coe_le_coe_iff.mp p]

/-- Common horizontal/vertical transformation of all exponential prices. -/
def move (w q : ℝ) := F.shift (fun l => w + q / C.a l)

theorem move_μ (w q : ℝ) (l x) :
    (F.move w q).μ l x = Real.exp q * Real.exp (C.a l * w) * F.μ l x := by
  rw [move, shift_μ, ← Real.exp_add,
    mul_add, mul_div_cancel₀ _ (C.a_ne l), add_comm _ q]

theorem move_out (w q : ℝ) (x) :
    (F.move w q).out x = Real.exp q * Real.exp (w / C.θ) * F.out x := by
  simp only [out, move_μ, Climate.a_some, div_eq_inv_mul, Finset.mul_expect]

theorem move_price (w q z : ℝ) (x : L) :
    (F.move w q).price z x = Real.exp q * F.price (z-w) x := by
  rw [price, move_μ, move_out, move_out, price, Climate.a_none]
  rw [show (z-w) / C.r = z / C.r + -C.r⁻¹ * w by ring,
    show -(z-w) / C.θ = -z / C.θ + w / C.θ by ring, Real.exp_add, Real.exp_add]
  ring

theorem move_low (w q z : ℝ) :
    (F.move w q).low z = Real.exp q * F.low (z-w) := by
  apply le_antisymm
  · obtain ⟨x, hx⟩ := F.exists_wins (z-w)
    rw [← hx.price_eq, ← move_price]
    exact low_le ..
  · refine le_ciInf fun x => ?_
    rw [move_price]
    exact mul_le_mul_of_nonneg_left (F.low_le ..) (Real.exp_pos q).le

theorem move_heat (w q : ℝ) :
    (F.move w q).heat = Real.exp q * F.heat := by
  simp only [heat, move_low, integral_const_mul, integral_sub_right_eq_self]

theorem low_of_zero (h : ∀ l, F.X l = 0) (z : ℝ) :
    F.low z = C.cross 0 0 z * rk (⊤ : L) := by
  have m (l x) : F.μ l x = rk x := by
    rw [μ, h]
    change mass _ (Score.constant 0) _ = _
    rw [mass_constant (C.a_ne _), mul_zero, Real.exp_zero, one_mul]
  have o (x) : F.out x = rk x := by simp [out, m]
  simp only [Climate.cross, neg_zero, zero_div, Real.exp_zero, mul_one]
  apply le_antisymm
  · cases le_total (Real.exp (z / C.r)) (Real.exp (-z / C.θ)) with
    | inl g => rw [min_eq_left g, ← m none, ← price_top]; exact low_le ..
    | inr g => rw [min_eq_right g, ← o, ← price_bot]; exact low_le ..
  · refine le_ciInf fun x => ?_
    rw [price, m, o, o]
    calc
      _ = _ * rk x + _ * (rk (⊤ : L) - rk x) := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left ..) (rk_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right ..) (sub_nonneg.mpr (rk_mono le_top)))

theorem heat_of_zero (h : ∀ l, F.X l = 0) : F.heat = rk (⊤ : L) := by
  simp [heat, low_of_zero F h, integral_mul_const, (C.cross_integrates 0 0).2]

end Legs

end OAI.Optimization.Langlands.Thermal
