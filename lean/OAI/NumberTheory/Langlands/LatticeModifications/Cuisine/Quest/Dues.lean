module

public import OAI.NumberTheory.Langlands.LatticeModifications.Mandate.FanColor
public import OAI.NumberTheory.Langlands.LatticeModifications.Price
import OAI.NumberTheory.Langlands.Jordan.Subdivision

/-!
# Station-wide bare contact charge
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest

set_option autoImplicit false

open Supply Mandate

variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
  {p : Nat.Primes} {l : S.Scope p} {y : ℕ → S.QuakeShape}

variable (P : Site l y)

/-- The peak-width argument sent to the Appointment. -/
abbrev hue (j : ℚ) (x : Col → ℚ) : S.clock.PeakWidth :=
  P.feather.paint (fun i => (x i : ℝ), j)

/-- Width threshold actually needed to earn positive contact. -/
structure Snow (j : ℚ) (x : Col → ℚ) : Prop where
  white : P.F.White x
  wide : P.rent.Wide (hue P j x)

def rate (j : ℚ) (x : Col → ℚ) : ℝ :=
  S.clock.contact P.s.w
    (S.clock.signed (S.clock.span (P.polar P.F (fun i => (x i : ℝ))))) j

def fee (j : ℚ) (x : Col → ℚ) (a : Worth.Mask S) : ℝ :=
  Worth.mass a a * rate P j x

variable {P} {j : ℚ} {x : Col → ℚ}

lemma Snow.pos (h : Snow P j x) : 0 < j := by
  have a := h.wide.pos
  rw [hue, Feather.paint_ap] at a
  exact Rat.cast_pos.mp a

lemma snow_of_clear (hP : P.Good) {g} (hg : P.Clear g) (hj : 0 < j)
    (hx : P.F.White x)
    (hi : g * j ≤ x P.i) (hk : g * j ≤ x P.j) : Snow P j x :=
  ⟨hx, hP.wide hg (fun i => Rat.cast_nonneg.mpr (hx.nonneg i)) (by positivity) hi hk⟩

open ClockData.PeakWidth

lemma rate_eq_raw : rate P j x = raw P.s.w (hue P j x) := by
  rw [raw, hue, Feather.paint_total, Feather.paint_ap]
  rfl

lemma gross {Ω} {e : Eagle P.s Ω} (he : e.Valid) :
    e.O.gross (hue P j x) = rate P j x := by
  rw [rate_eq_raw]
  exact he.usable.gross _

open _root_.MeasureTheory

private lemma mass_around {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] [LocallyCompactSpace X] [T2Space X] [Nonempty X]
    {μ : Measure X} [SFinite μ] [IsFiniteMeasureOnCompacts μ] [μ.IsOpenPosMeasure]
    (m : Jordan μ) : ∃ Ω ≥ m, 0 < μ.real Ω := by
  let x : X := Classical.ofNonempty
  obtain ⟨b,o,h,-⟩ := Jordan.exists_open μ (x := x) Filter.univ_mem
  have p := o.measure_pos μ ⟨x,h⟩
  refine ⟨m ⊔ b, le_sup_left, ENNReal.toReal_pos ?_ (Jordan.finite _)⟩
  apply ne_of_gt
  apply lt_of_lt_of_le p (measure_mono _)
  exact (le_sup_right (a := m) (b := b))

lemma exists_around (a : Worth.Mask S) : ∃ Ω ≥ a, 0 < Worth.mass Ω Ω := by
  simpa only [Worth.mass, inf_idem] using mass_around a

lemma fee_clip {a Ω : Worth.Mask S} (h : a ≤ Ω) :
    fee P j x a = Worth.mass Ω a * rate P j x := by
  simp only [fee, Worth.mass, inf_idem, inf_eq_right.mpr h]

lemma mass_pos_of_ne {c : ℝ} {a : Worth.Mask S} (h : c * fee P j x a ≠ 0) :
    0 < Worth.mass a a :=
  lt_of_le_of_ne measureReal_nonneg (fun e => h (by rw [fee, ← e, zero_mul, mul_zero]))

end OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Quest
