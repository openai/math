module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Sensor
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Canopy
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf.Funding

/-!
Interface to local arithmetic. At infinity, bounded window depth
sees all cross loss between separated scalar masks. At the remaining
places it suffices to account for that loss by a bounded potential.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf

open _root_.MeasureTheory Tiles Angular FundamentalCurve TimeGroup LieQuotient

variable {B : Base} {T : Tower B} {q : LieQuotient T.K} {c : Backdrop T}

/-- Basic cost scale on a band. -/
def rate {K : Sky} (r : Ribbon K) (s : Side) (b : Band) : ℝ :=
  Real.exp b.t * amp r s b ^ 2

theorem rate_nonneg {K : Sky} (r : Ribbon K) (s : Side) (b : Band) : 0 ≤ rate r s b :=
  mul_nonneg (Real.exp_pos _).le (sq_nonneg _)

/-- Difference outside the box on the base. -/
def Sep (h : q ≤ c.q) (M : ℝ) (u v : Shutter c.sky) : Prop :=
  ∀ z ∈ u.set, ∀ w ∈ v.set, map (projOfLE h) (z⁻¹ * w) ∉ expBox (Real.exp (-M))

variable [B.Valid] [T.Valid] [HaveStabilizers]

structure Station (h : q ≤ c.q) {S : Static} (F : Surface c.sky S)
    (X : Shape c.sky) (M W : ℝ) where
  E : Type
  [meas : MeasurableSpace E]
  μ : Measure E
  [prob : IsProbabilityMeasure μ]
  sensor : Sensor F X μ
  walks (e : E) : sensor.walk e ∈ (zones h 1).walks
  responds : sensor.Responds (M * W)
  pot (u : Shutter c.sky) : ℝ
  nn (u) : 0 ≤ pot u
  bound (u) : pot u ≤ W
  covers {u v} (hd : Disjoint u.set v.set) (hs : Sep h M u v)
    (hu : (u.shape X).Regular) (hv : (v.shape X).Regular) (hw : ((u ⊔ v).shape X).Regular)
    (A : Alphabet) :
    pot u + pot v + sensor.rest (u.cut (⊤ : (F.slot X).Cut A)) (v.cut ⊤) ≤ pot (u ⊔ v)

attribute [instance] Station.meas Station.prob

/-- A station can be produced using a low deck. Constant only needs
to be uniform beyond one fixed base level q. -/
def Reception (q : LieQuotient T.K) (C : ℝ) : Prop :=
  ∀ [B.R.NeutralTensor] {c : Backdrop T} [c.Valid] (h : q ≤ c.q)
    {S : Static} {F : Surface c.sky S}, F.SlotLaw →
    ∀ {a : MountOp S B.R}, a.Valid →
    ∀ {A : T.Atlas} [A.Valid] [A.Unit] {D : LowDeck (c.seat A) a F}, D.Good →
    ∀ (r : Ribbon c.sky) (s : Side) {b : Band}, b.Good → (r.slot s b).Regular →
    ∀ {M : ℝ}, 1 ≤ M → Nonempty (Station h F (r.slot s b) M (C * rate r s b))

end OAI.NumberTheory.Langlands.GaloisReciprocity.Leaf
