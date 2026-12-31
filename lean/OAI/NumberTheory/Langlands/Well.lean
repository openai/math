module

public import OAI.NumberTheory.Langlands.ScaleBay
public import OAI.NumberTheory.Langlands.WeightMonodromy.ChipCore
public import OAI.NumberTheory.Langlands.PosReal

/-!
# The well

Micro entropies normalized to desired rates. One horizontal
Witt chip per index. We can draw "tanks" at any choice of
temperature units by ultralimit.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.EN

/-- If rates already calibrated, need only temperature scales. -/
@[implicit_reducible] def unitScale {I : Type} (u : I → PosReal) : ULScale I :=
  ⟨fun _ => 1, fun i => u i, fun _ => one_pos, fun i => (u i).2⟩

namespace unitScale

variable {I : Type} (u : I → PosReal) (i : I)

theorem R : (unitScale u).R i = 1 := rfl
theorem T : (unitScale u).T i = u i := rfl
theorem D : (unitScale u).D i = u i := by rw [ULScale.D, T, R, Real.sqrt_one, mul_one]
theorem L : (unitScale u).L i = u i := by rw [ULScale.L, T, R, mul_one]

end unitScale
end OAI.NumberTheory.Langlands.EN

namespace OAI.NumberTheory.Langlands.WeightMonodromy

open Filter EN MT

namespace WChip

/-- Shell start at baseline energy e. -/
def start (p : ℕ) (e : PosReal) : ℝ :=
  -(Real.log e + Real.log p + Real.log (Real.log p))

/-- Depth per unit temperature. -/
def price (p : ℕ) (t : ℝ) : ℝ :=
  (Real.exp t * Real.log p)⁻¹

variable (p : ℕ) [hp : Fact p.Prime]

theorem price_pos (t : ℝ) : 0 < price p t :=
  inv_pos.mpr (mul_pos (Real.exp_pos _) (Real.log_pos (by exact_mod_cast hp.out.one_lt)))

theorem price_strictAnti : StrictAnti (price p) := by
  intro x y h
  have hl : 0 < Real.log p := Real.log_pos (by exact_mod_cast hp.out.one_lt)
  simp only [price, ← one_div]
  exact one_div_lt_one_div_of_lt (mul_pos (Real.exp_pos x) hl)
    (mul_lt_mul_of_pos_right (Real.exp_strictMono h) hl)

theorem price_start (e : PosReal) : price p (start p e) = p * (e : ℝ) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have hl := Real.log_pos hp'
  rw [price, start, Real.exp_neg, Real.exp_add, Real.exp_add, Real.exp_log e.2,
    Real.exp_log (zero_lt_one.trans hp'), Real.exp_log hl]
  field_simp

theorem price_mem {e : PosReal} {t : ℝ} (ht : t ∈ shell p (start p e)) :
    price p t ∈ Set.Ioc (e : ℝ) (p * (e : ℝ)) := by
  have hp' : 1 < (p : ℝ) := by exact_mod_cast hp.out.one_lt
  have he : (e : ℝ) = price p (start p e + Real.log p) := by
    have hl := Real.log_pos hp'
    have h := e.2
    rw [price, start, Real.exp_add, Real.exp_neg, Real.exp_add, Real.exp_add,
      Real.exp_log h, Real.exp_log (zero_lt_one.trans hp'), Real.exp_log hl]
    field_simp
  exact ⟨he.trans_lt (price_strictAnti p ht.2),
    ((price_strictAnti p).antitone ht.1).trans_eq (price_start p e)⟩

end WChip

variable [Env] {I : Type}

/-- A reservoir of physical calibration models. -/
structure Well (d : LabScale I) (p : ℕ) [Fact p.Prime] (e : I → PosReal) where
  geo : I → Geo finiteKit
  [control (i : I) : Control (geo i)]
  [split (i : I) : Split (geo i)]
  rates (i A) : rate (geo i) A = logCard A / d.R i
  chip (i) : WChip (geo i) p .base (WChip.start p (e i))

namespace Well

attribute [instance] control split

variable {d : LabScale I} {p : ℕ} [Fact p.Prime] {e : I → PosReal}
  (w : Well d p e)

/-- A macro calibration. -/
structure Tank (u : I → PosReal) where
  G : Geo d.kit
  [control : Control G]
  [split : Split G]
  L : GeoUL d.family.lens (unitScale u) w.geo G
  rates (A) : rate G A = d.rate A

namespace Tank

attribute [instance] control split

variable {w} {u : I → PosReal} (t : w.Tank u)

@[implicit_reducible] def patchbay : Patchbay d.family (unitScale u) :=
  t.L.patchbay t.rates

theorem mail (h : Tendsto d.R d.U.f atTop) : t.patchbay.Mail :=
  t.L.patchbay_mail t.rates h

end Tank
end Well

end OAI.NumberTheory.Langlands.WeightMonodromy
