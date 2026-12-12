module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierArray

/-!
# The §13 optical tests at a place

Cell/Hall level of *Arithmetic estimates* §13.2. Includes the volume identity
and invariance statements. The hypotheses specify the array and its
entries; construction of the array under the arithmetic hypotheses
is separate. Also separate: interpretation of relative law,
recovery by testing on dense strikes, realizing the presentations
by arithmetic tests.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation Batch ShiftedLattice Circuit Window VolumeComparison

variable {K ι : Type} [Field K] [OperatorBounds]

/-- Optical test data: macroscopic unit is `R/√2` or `R` per
distance convention (paper uses √2 times distance/R).
`L = M * R` is the envelope in raw units. -/
structure Optic (F : Pod ι) (a : PrescribedBranch K) (w : Board ι) (X : Reg ι) where
  A : F.H (a.hub w X)
  D : F.H X
  G : F.H X
  L : ℝ

namespace Optic

variable {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
variable (o : Optic F a w X)

/-- Reference repeated. -/
def D₀ := a.repeatHub F w o.D
/-- Baseline repeated. -/
def G₀ := a.repeatHub F w o.G

/-- The innovation. -/
def I := scan w.mid o.A.toCell
/-- Reference on the same window. -/
def ref := (a.repeatPane F w o.D).toCell
def baseline := (a.repeatPane F w o.G).toCell

/-- Test distance, before macroscopic scaling. -/
def gauge := dist o.I o.ref

/-- Presentation on the full register. `none` = U; `some v` = Uv. -/
def U : Option ℝ → Ground F.C (F.safe (a.hub w X))
  | none => fill w.mid o.A.toCell (shift o.G₀.toCell o.L)
  | some v => fillMore w.mid o.A.toCell (shift o.G₀.toCell o.L)
      (shift o.D₀.toCell v)

/-- Change ordering by (`π i`)⁻¹. Thus new branch j gets former
branch `π i j`. Letting the ordering vary through the cloud index;
always the same reordering across samples. -/
def twist (π : ι → Equiv.Perm (Fin a.d)) : Optic F a w X :=
  let Y := F.post w.all ◇ F.post a.array ◇ F.post X
  let g : Y ⇝ Y := idG ⨷ MatrixIso.perm (fun i => (π i).symm) ⨷ idG
  {o with A := run (X := Hall F.C) (AdmissibleGate.ofDoor g) o.A}

structure Facts : Prop where
  A_strip : Strip o.A o.G₀ o.L
  D_strip : Strip o.D₀ o.G₀ o.L
  I_strip : Strip o.I o.baseline o.L
  ref_strip : Strip o.ref o.baseline o.L
  strip : Strip o.I o.ref (2*o.L)
  calls (v : ℝ) :
    vol (o.U (some v)) - vol (o.U none) =
      liftH (call o.I o.ref (-v) / w.P)

/-- The corresponding permutation on the window. -/
def swing (π : ι → Equiv.Perm (Fin a.d)) (x : F.E (a.pane w X)) :
    F.E (a.pane w X) :=
  let Y := F.post w.win ◇ F.post a.array ◇ F.post X
  let g : Y ⇝ Y := idG ⨷ MatrixIso.perm (fun i => (π i).symm) ⨷ idG
  run (X := Cell F.W) g x

/-- Full certificate quantified over apertures etc. -/
structure Report (ω : Circle) (θ : Spin) (f : Spin → F.H X) : Prop extends o.Facts where
  samples : a.FourierArray F w ω θ f o.A
  uniqueness : ∀ y, a.FourierArray F w ω θ f y → y = o.A
  reorder (π : ι → Equiv.Perm (Fin a.d)) (y : F.H (a.hub w X)) :
    Fan (F.ok (X := a.array.prod X))
      (fun l j => (f (a.angLim w F.b.U ω θ l (fun i => π i (j i)))).toCell)
      y.toCell ↔ y = (o.twist π).A
  twist_gauge π : (o.twist π).gauge = o.gauge
  twist_vol π v : vol ((o.twist π).U v) = vol (o.U v)
  change_root {ω' : Circle} {θ' : Spin} :
    IsPrimitiveRoot (ω : ℂ) a.d → IsPrimitiveRoot (ω' : ℂ) a.d →
      θ true = θ' true → θ false ^ a.d.val = θ' false ^ a.d.val →
      ∃ π, a.FourierArray F w ω' θ' f (o.twist π).A

end Optic

/-- *Arithmetic estimates* K5.2: deterministic volume-call identity and stability.
Assumes the optical array; constructing it and the actual volumes by
arithmetic data is separate. The predicate `Optic.Report` is used
again in that construction. -/
class Optics : Prop where
  report {K ι : Type} [Field K] [OperatorBounds]
      {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
      (o : Optic F a w X) (ω : Circle) (θ : Spin) (f : Spin → F.H X) :
    Cheap F.W.toPace w.all →
    Cheap F.W.toPace a.array →
    a.FourierArray F w ω θ f o.A →
    (∀ t, Strip (f t) o.G o.L) →
    Strip o.D o.G o.L →
    o.Report ω θ f
  perm {K ι : Type} [Field K] [OperatorBounds]
      {F : Pod ι} {a : PrescribedBranch K} {w : Board ι} {X : Reg ι}
      (π : ι → Equiv.Perm (Fin a.d)) :
    (∀ o o' : Optic F a w X, dist (o.twist π).A (o'.twist π).A = dist o.A o'.A) ∧
    Isometry (Optic.swing π : F.E (a.pane w X) → _) ∧
    ∀ (o : Optic F a w X) (p : Fin w.P),
      scan p (o.twist π).A.toCell = Optic.swing π (scan p o.A.toCell)

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
