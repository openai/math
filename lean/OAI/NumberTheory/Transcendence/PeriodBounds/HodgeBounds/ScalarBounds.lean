module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HodgeEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HoleCost.Deposit
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.HyperbolicMarks
public import OAI.NumberTheory.Transcendence.PeriodBounds.DigitWindows.MatrixGates

/-!
# Scalar bounds

*Arithmetic estimates* H/K. Actual costs and logarithmic loss, uniformly in centers.
The band field at lifted markings and its anchor distances.
See also Kettle (in solution modules) for the internal proof use
of a scalar bound.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds

open Arena SurfaceMetric OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped UpperHalfPlane

variable {T : Type} [TopologicalSpace T] {P : MarkedLines T} {u : T}
  {I : Type} [DecidableEq I] [Fintype I]

def HyperbolicMarking.label (s : HyperbolicMarking P u) [Digit] (b : MarkedBlock P I) (K : Region) :
    deck s.p →* Equiv.Perm (Keys I K) :=
  (DigitWindows.ccontra (Word K)).comp (s.mon b)

/-- Squared oscillation in raw units. -/
def ringSq [Digit] {A : Arena} {X : Type} [Alphabet X]
    (k : ℝ) (x y : A X) (c : ℝ) : ℝ :=
  k^2 / 2 * (dist x (A.anchor X c) - dist y (A.anchor X c)) ^ 2

/-- Field and invoice reading.

k: size parameter. D: clearance hypothesis. d: negative log radius divided by k.
C: Lipschitz exponent. L: constant for logarithmic loss. M: absorbs loss constants.
ε: raw energy coefficient. δ: scaled diameter-square coefficient. -/
structure MarkingBounds [Digit] {A : Arena} (b : MarkedBlock P I) (t : Therm) {K : Region}
    (F : P.Y → A (Keys I K)) (k D d C L M ε δ : ℝ) : Prop where
  caps (x) : Caps t.l t.u (F x)
  change (x y p) : F y = run (DigitWindows.ccontra (Word K) (b.change x y p)) (F x)
  add {u : T} (s : HyperbolicMarking P u) (γ i j) :
    s.label b K γ (i+j) = s.label b K γ i + s.label b K γ j
  equiv {u : T} (s : HyperbolicMarking P u) (γ : deck s.p) (w : ℍ) :
    F (s.loft.mark (γ.val w)) = run (s.label b K γ) (F (s.loft.mark w))
  lip {u : T} (s : HyperbolicMarking P u) :
    LipschitzWith (Real.exp (C*k)).toNNReal (F ∘ s.loft.mark)
  energy {u : T} (s : HyperbolicMarking P u) :
    k^2 / 2 * A.price s.p (F ∘ s.loft.mark) ∈ Set.Icc 0 (ε*k*Real.log k)
  edge {u : T} (s : HyperbolicMarking P u) (z w : ℍ)
      (clear : Edges (P.U u) (s.p z) (s.p w) D k) :
    Twins (P.U u) (s.p z) (s.p w) (-d*k) ∧
    let x := F (s.loft.mark z)
    let y := F (s.loft.mark w)
    let loss := L * (Real.log (dist (s.p z : ℂ) (s.p w : ℂ)) - -d*k)
    loss ∈ Set.Icc 0 (M*k) ∧
    ∃ j,
      LabelInvoice (s.label b K) z w (-d*k) x y j ∧
      k^2 / 2 * j ∈ Set.Icc 0 (ε*k*Real.log k) ∧
      (∀ c, ringSq k x y c ≤ loss * (k^2 / 2 * j)) ∧
      loss * (k^2 / 2 * j) ≤ δ*k^2*Real.log k

open Filter _root_.Topology Metric

/-- Uniform hole cost and logarithmic loss.
Also includes geometry for exhibiting an edge to a fixed compact patch. -/
structure ScalarBounds : Prop where
  stands {T : Type} [TopologicalSpace T] {P : MarkedLines T} (hp : P.Punctured)
    (x : P.Y) : ∃ s : HyperbolicMarking P (P.base x), s.atMark = x
  bench {T : Type} [TopologicalSpace T] {P : MarkedLines T} (hp : P.Punctured)
    (S : Set T) (compact : IsCompact S) (R : ℝ) :
    ∃ z : ℂ, (∀ u ∈ S, closedBall z 1 ⊆ (P.U u : Set ℂ)) ∧
      ∃ D, ∀ k, 0 ≤ k → ∀ x, P.base x ∈ S → P.Admits R k x →
      ∃ (s : HyperbolicMarking P (P.base x)) (w : ℍ), s.atMark = x ∧ (s.p w : ℂ) = z ∧
        1 ≤ dist (s.p s.start : ℂ) z ∧
        Edges (P.U (P.base x)) (s.p s.start) (s.p w) D k
  sound [Digit] [Arena.Facts] [OriginalSpaceLaws]
    {α : Type} (Z : ThermalSequence α)
    {N : ℕ} {t : Therm} {W : Square Z.B t} (gridBounds : GridBounds Z.K N W)
    {T : Type} [TopologicalSpace T] {P : MarkedLines T} (hp : P.Punctured)
    {I : Type} [Fintype I] [DecidableEq I] {b : MarkedBlock P I} {E : ArchChart b}
    (plays : E.Plays N)
    (D : ℝ) :
    ∃ C > (0 : ℝ), ∃ L > (0 : ℝ),
      ∃ ε : α → ℝ, (∀ i, 0 < ε i) ∧ Tendsto ε Z.B.U (𝓝 0) ∧
        ∀ᶠ d in atTop, ∃ M > (0 : ℝ), ∃ δ : α → ℝ, Tendsto δ Z.B.U (𝓝 0) ∧
          ∀ᶠ i in Z.B.U, ∀ K,
            MarkingBounds b t (E.deposit W i K) (Z.K.height i) D d C L M (ε i) (δ i)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds
