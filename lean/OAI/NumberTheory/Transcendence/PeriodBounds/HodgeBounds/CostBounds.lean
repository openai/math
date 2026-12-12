module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ArchChart
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FixedScaleAccuracy
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.JointHits
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.StateLaws
public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Beta.Tariff
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates

/-!
# A wallet

Qualification summaries used for §H.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Matrix SurfaceMetric Arena LimitStates Filter OAI.NumberTheory.Transcendence.Schanuel Circuit MovingFlags ArithmeticLayout

variable [Digit] {T : Type} [TopologicalSpace T] {P : MarkedLines T}
  {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I}

namespace ArchChart

variable {A : Arena} {t : Therm} {K : Region}

/-- Per-band calibration and field budget.
The price allowance is an *absolute* integral allowance. -/
structure CalibrationBudget (E : ArchChart b) (k : ℝ) (t : Therm)
    (f : P.Y → A (Keys I K)) (m : A (Keys I K)) (c ε : ℝ) : Prop where
  caps (x) : Caps t.l t.u (f x)
  mark : Caps t.l t.u m
  change (x y p) : f y = run (DigitWindows.ccontra (Word K) (b.change x y p)) (f x)
  lip {u} (s : HyperbolicMarking P u) : LipschitzWith (Real.exp (c*k)).toNNReal (f ∘ s.loft.mark)
  price {u} (s : HyperbolicMarking P u) : A.price s.p (f ∘ s.loft.mark) ≤ ε * (Real.log k / k)
  hit (hot : Bool) (n : (b.bell hot).Name) (x) (hx : x ∈ P.landing) (rev : Bool) (i : I) :
    let v := (b.bell hot).note n x
    dist (run (duet hot (tip hot (pluck rev i v))) (f x ⊠ m)) (f x ⊠ m) ≤ c * E.gauge hot n x

omit [Digit] in
lemma gauge_nonneg (E : ArchChart b) (hot : Bool) (n : (b.bell hot).Name) (x) :
    0 ≤ E.gauge hot n x :=
  Real.sqrt_nonneg _

variable {E : ArchChart b}

theorem CalibrationBudget.large {f : P.Y → A (Keys I K)} {m : A (Keys I K)}
    {k c ε : ℝ} (h : E.CalibrationBudget k t f m c ε) (hk : 0 ≤ k) {d : ℝ} (le : c ≤ d) :
    E.CalibrationBudget k t f m d ε where
  caps := h.caps
  mark := h.mark
  change := h.change
  lip s := (h.lip s).weaken (by gcongr)
  price s := h.price s
  hit hot n x hx rev i := (h.hit hot n x hx rev i).trans
    (mul_le_mul_of_nonneg_right le (gauge_nonneg ..))

open scoped UpperHalfPlane in
theorem CalibrationBudget.deck {f : P.Y → A (Keys I K)} {m : A (Keys I K)}
    {k c ε : ℝ} (h : E.CalibrationBudget k t f m c ε)
    {u} (s : HyperbolicMarking P u) (γ : SurfaceMetric.deck s.p) (z : ℍ) :
    f (s.loft.mark (γ.val z)) = run (DigitWindows.ccontra (Word K) (s.mon b γ)) (f (s.loft.mark z)) := by
  rw [s.mon_eq b γ z]
  exact h.change ..

variable {α : Type} {B : Batch α}

structure Solvent (E : ArchChart b) (k : LogScale B.U) (t : Therm) (f : Bank B P I)
    (m : Note B I) : Prop where
  caps (j K x) : Caps t.l t.u (f j K x)
  played : IsExternalMark k t m
  often : ∀ᶠ c in atTop, ∀ ε > 0, ∀ᶠ j in B.U, ∀ K,
    E.CalibrationBudget (k.height j) t (f j K) (m j K) c ε

end ArchChart
end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
