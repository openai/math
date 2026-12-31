module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Wires.Frame.Lift
public import OAI.NumberTheory.Langlands.FundamentalCurve.PitchLaw
public import OAI.NumberTheory.Langlands.FundamentalCurve.Standard.SpanData.Span
public import OAI.NumberTheory.Langlands.FundamentalCurve.OrbitsCompactAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.ShadowAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Eval.SpotShift

/-!
# The stages of the span — tower definitions
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Tower
open Shadow Standard
open scoped Ac

variable {B : Base} [B.R.NeutralTensor]

abbrev Evaluations (B : Base) (p : Nat.Primes) := (B.compact p).Eval

variable (T : Tower B) [SecondCountableTopology T.K]

/-- Testing a pole and reading reduced window rank on a word. -/
def wPole {p} (e : Evaluations B p) (w : B.pool.Word) (r : ℝ)
    (f : Mor w.baseObj w.baseObj) : Prop :=
  -↑r ≤ e.depth (B.R.ofNG w.baseObj) (B.R.ofNG w.baseObj) f

def wRead {p} (e : Evaluations B p) (w : B.pool.Word) (a t : ℝ)
    (f : Mor w.baseObj w.baseObj) : ℝ :=
  e.qShift (B.R.ofNG w.baseObj) (B.R.ofNG w.baseObj) f a t /
    B.R.rkNG (aid w.baseObj)

/-- Scalar (low) and full levels. -/
abbrev low : T.Level := .lie ⊥
abbrev high : T.Level := .full

/-- Aperture computed on arbitrary word representatives. -/
def ambientAperture {p} (e : Evaluations B p) : Aperture B.model where
  pole a := T.low.frame.lift (fun w f => wPole e w a f)
  q a t := T.low.frame.lift (fun w f => wRead e w a t f)

/-- Circle over a finite prime. -/
def Level.circles {T : Tower B} [SecondCountableTopology T.K]
    (L : T.Level) [L.CompactLaws] : Circles L.arena where
  over p a := ∃ x : L.CompactPt, x.label = p ∧ x.pt = a
  action := by
    rintro p a ⟨x,h,rfl⟩ z
    change L.Z at z
    exact ⟨z • x, ((Level.CompactLaws.label_eq ..).mpr ⟨z,rfl⟩).symm.trans h,rfl⟩

/-- Lens and residue models. Test ambient pole; optionally also require
horizontal rationality at a designated level (e.g., scalar or full).
The generic model is unchanged. -/
def apertureAt (mode : Option T.Level) {p} (e : Evaluations B p) : Aperture B.model where
  pole a x := (T.ambientAperture e).pole a x ∧ ∀ L ∈ mode, L.score.rat x
  q := (T.ambientAperture e).q

/-- Window requirements, including well-definedness. -/
class ApertureRules where
  mode : Option T.Level
  law {p} (e : Evaluations B p) :
    (T.apertureAt mode e).Laws T.low.score.rank
  ambient {p} (e : Evaluations B p) :
    (T.ambientAperture e).Laws T.low.score.rank
  pole {p} (e : Evaluations B p) (w a f) :
    (T.ambientAperture e).pole a (B.put w f) ↔ wPole e w a f
  q {p} (e : Evaluations B p) {w a f} (h : wPole e w a f) (t) :
    (T.ambientAperture e).q a t (B.put w f) = wRead e w a t f
  raise (L : T.Level) {x} : T.low.score.rat x → L.score.rat x

variable [T.ApertureRules]

abbrev aperture {p} := T.apertureAt (p := p) (ApertureRules.mode (T := T))

def scope : Scope (Evaluations B) B.model where
  rank := T.low.score.rank
  window := T.aperture
  law := ApertureRules.law (T := T)

/-- Availability of a full palette for standard poses. -/
class Sized : Prop where
  enough : Nonempty (Palette T.scope.model)

variable [∀ L : T.Level, L.CompactLaws] [∀ L : T.Level, L.CoreScores]

/-- Leftward (full horizontal) stage data. -/
def mid : SpanData T.high.arena B.model where
  sc := T.high.score
  circles := T.high.circles
  palette := B.palette _

variable [T.Sized]

/-- Standard (scalar horizontal) stage data. -/
def right : StageData (Evaluations B) T.low.arena B.model where
  sc := T.low.score
  circles := T.low.circles
  scope := T.scope
  palette := Classical.choice (Sized.enough (T := T))
  center {p} e := (T.low.compactPt p e).pt

class Fabric : Prop where
  good : T.right.Good
  includes : T.mid.Includes T.right

end OAI.NumberTheory.Langlands.FundamentalCurve.Tower
