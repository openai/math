module

public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.Nesting
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.BandAverages
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.StepComparison
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.DigitArithmetic
public import OAI.NumberTheory.Transcendence.PeriodBounds.FullBand.SquareRoots

/-!
# Macroscopic order and finite restrictions

Statement. *Arithmetic estimates* §E8 (including Smith squeeze), wire shear corollary
in §G1, *p-adic Schanuel* appendix change-of-band. All prime radices.

`Ledger`: the full statement. Includes some spelling out where the
paper leaves calculations implicit.

* The imported specifications usable separately also serve as
  the main components here. In particular:
  * `Core`: full band convention including observation of operations
    on representatives (`Display`). GL-action invariance.
  * `Robust`: exponential approximation and robustness.
  * `Lens` + `Nesting`: preservation on intervals and nested restriction.
  * `ChordLaw`, `DiskLaw`, `BaryLaw`: averaging.
  * `BandStepComparison`: comparison with steps.
  * `Numeric`: Smith squeeze.
* `Unscaled`, `Extra`: further clauses. Some representation details;
  spelling out formula (D7) and the claims on triangular changes;
  also explicitly reading d itself as `rooted` of d².
* `MomentPin`: to apply `BaryLaw` even when hypotheses
  hold on a support.

The supporting library includes many uses of these laws or underlying
pieces *as hypotheses* (not solutions of those components); e.g.
the modular lattice structure is available assuming `Core`.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.FullBand

open Filter Set LimitStates OAI.NumberTheory.Transcendence.Schanuel.Circuit
open scoped Alphabet

section

variable [Digit]

/-- Claims before macroscopic normalization. -/
structure Unscaled (t : Therm) (I : Type) [Fintype I] [DecidableEq I] : Prop where
  maxwell_charge {A : Arena} [A.FlagInterpolation] [A.Fold] {x : StateSpace A t I} (mx : x.RMaxwell)
    (loc : x.Localized) :
    x.act (-1) = x ∧
    x.D x = ENNReal.ofReal (Nat.card I * t.width * Real.log 2 / 2)
  to_real_maxwell {A : Arena} [A.FlagInterpolation] [A.Fold] {x : ComplexState A t I} :
    x.Maxwell → x.RMaxwell
  finite_D {A : Arena} [A.FlagInterpolation] [A.Fold] {x y : StateSpace A t I}
    (loc : x.Localized) (loc' : y.Localized) {s} (hs : 0 ≤ s) :
    x.Ds s y ≠ ⊤ ∧ (x.act (-1)).Ds s y ≠ ⊤
  uniform_comparisons {A : Arena} [A.FlagInterpolation] [A.Fold] (x y : StateSpace A t I) (J) :
    (x.act (-1)).restrict J = run (Equiv.neg _) (x.restrict J) ∧
    Arena.D ((x.act (-1)).restrict J) (y.restrict J) =
      Arena.defect (fun a => -a) (y.restrict J) (x.restrict J) ∧
    ENNReal.ofReal (Arena.D (x.restrict J) (y.restrict J)) ≤ x.D y
  radial_width (n : ℕ) :
    width (Labels (radial n : DigitBand I)) = Nat.card I * (2*(n:ℝ)) * Real.log Digit.val

  near_step (a : Bond) :
    ∃ K, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {j} {x : StateSpace A t I}, x.Both a j →
      dist x.val (AmbientSpace.step A t I j) ≤ K ∧
      ∀ J, dist (x.restrict J) (J.step A t j) ≤ K
  located (a : Bond) :
    ∃ b, ∀ {A : Arena} [A.FlagInterpolation] [A.Fold] {x : StateSpace A t I}, x.Both a 0 →
      x.Close b 1 ∧ ∀ s, (x.sliceLow s).Close b 1 ∧ (x.sliceHigh s).Close b 1

variable [Core] {α : Type}

/-- Further macroscopic claims on a fervent batch. -/
structure Extra (B : Batch α) [B.VanishingBatch] (t : Therm)
    (I : Type) [Fintype I] [DecidableEq I] : Prop where
  modular_lattice : IsModularLattice (FullBand B t I)
  shows (a : FullBand B t I) : a.rep.Shows a
  change {x y : BandFamily B t I} {a} : x.Shows a → (∀ᶠ i in B.U, y i = x i) → y.Shows a
  populate (i : α) :
    (∃ x : StateSpace (B.arena i) t I, x.Localized ∧ x.RMaxwell) ∧
    (∃ x : ComplexState (B.arena i) t I, x.Localized ∧ x.Maxwell)
  patch {x : BandFamily B t I} {a} (hx : x.Shows a)
    (p : ∀ i, StateSpace (B.arena i) t I → Prop)
    (all : ∀ i, ∃ z, p i z) (ok : ∀ᶠ i in B.U, p i (x i)) :
    ∃ y : BandFamily B t I, y.Shows a ∧ (∀ᶠ i in B.U, y i = x i) ∧ ∀ i, p i (y i)

  say_default (a : FullBand B t I) : a.fullIn default = a.full
  full_order (a b : FullBand B t I) (u) : a.fullIn u ≤ b.fullIn u ↔ a ≤ b
  restrict_order (J) : Monotone (fun a : FullBand B t I => a.restrict J)

  deeper_shows {J : α → DigitBand I} {x : Raw B (fun i => Labels (J i))} {a}
    (hx : x.Shows a) (u) :
    Raw.Shows (fun p => x p.1) (a.deeper u)
  radial_enough (u) (J : α → DigitBand I) :
    ∀ᶠ (p : α × ℕ) in (B.deepIn u).U, J p.1 ≤ radial p.2

  D7 (a b : FullBand B t I) (h : a.Local b) :
    IntervalIntegrable (fun s => (a.Dshift s b).toReal) MeasureTheory.volume 0 t.width ∧
    (∀ s ∈ Icc (0:ℝ) t.width, a.Dshift s b = algebraMap ℝ _ (a.Dshift s b).toReal) ∧
    a.sq b = algebraMap ℝ _
      (2 * ∫ s in 0..t.width, (a.Dshift s b).toReal + (b.Dshift s a).toReal)
  sq_bound (a b : FullBand B t I) :
    a.sq b ≤ algebraMap ℝ _ t.width * (a.D b + b.D a)
  full_d (a b : FullBand B t I) (u) :
    rooted ((a.fullIn u).sq (b.fullIn u)) = B.belowIn u (rooted (a.sq b))

  D_nonnegative (a b : FullBand B t I) : 0 ≤ a.D b
  smith_d {g : α → Matrix I I ℝ} {p : α → ℕ} (h : ∀ᶠ i in B.U, Margin (g i) (p i))
      (a b : FullBand B t I) (J) :
    rooted (((a.act g).onBand J).sq ((b.act g).onBand J)) ≤
      rooted ((a.onBand (fun i => (J i).widen (p i))).sq (b.onBand (fun i => (J i).widen (p i))))

  same_length {g : α → Matrix I I ℝ} (h : ∀ᶠ i in B.U, IsUnit (g i)) (a b : FullBand B t I) :
    (a.act g).length - (b.act g).length = a.length - b.length
  lattice_symmetry {g : α → Matrix I I ℝ} (h : ∀ᶠ i in B.U, IsUnit (g i))
      (a b : FullBand B t I) :
    (a.act g ≤ b.act g ↔ a ≤ b) ∧
    (a ⊓ b).act g = a.act g ⊓ b.act g ∧
    (a ⊔ b).act g = a.act g ⊔ b.act g

  dial_shows {x : BandFamily B t I} {a} : x.Shows a → ∀ s, (x.dial s).Shows (a.dial s)
  dial_fixed {a : FullBand B t I} (m : a.RMaxwell) (s) (c : ℝ) (h : ∀ᶠ i in B.U, |s i| ≤ c) :
    a.dial s = a

  forget {a : ComplexBand B t I} : a.Maxwell → a.RMaxwell
  normalized {x y : BandFamily B t I} {a b} : x.Shows a → y.Shows b →
    a.RMaxwell → b.RMaxwell →
    (x.normalizedLow y).Shows (a ⊓ b) ∧ (x.normalizedHigh y).Shows (a ⊔ b)
  shear {x y : BandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b)
    (m : a.RMaxwell) (le : b ≤ a)
    (z : α → ℝ) (c : ℝ) (h : ∀ᶠ i in B.U, ‖z i‖ ≤ c) :
    ((x.tensor y).act (fun i => Matrix.fromBlocks 1 0 (z i • 1) 1)).Shows (a.tensor b)
  complex_tensor {x y : ComplexBandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b) :
    (x.ctensor y).Shows (a.ctensor b)
  shear_label {x y : ComplexBandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b)
    (m : a.Maxwell) (le : b ≤ a)
    (z : α → ℂ) (c : ℝ) (h : ∀ᶠ i in B.U, ‖z i‖ ≤ c) :
    ((x.ctensor y).label (fun i => Matrix.fromBlocks 1 0 (z i • 1) 1)).Shows (a.ctensor b)

  shear_wire {x : I → ComplexBandFamily B t Unit} {a} (hx : ∀ i, (x i).Shows (a i))
    {i j : I} (ne : i ≠ j) (m : (a i).Maxwell) (le : a i ≤ a j)
    (z : α → ℂ) (c : ℝ) (h : ∀ᶠ k in B.U, ‖z k‖ ≤ c) :
    (BandFamily.cfamily x).Shows (cfamily a) ∧
    ((BandFamily.cfamily x).wire (fun k => 1 + Matrix.single j i (z k))).Shows (cfamily a)

  link {x y : BandFamily B t I} {a b} (hx : x.Shows a) (hy : y.Shows b) (r : α → unitInterval) :
    (CalibrationTest.geo B t I r).Good (CalibrationTest.link x y) ∧
    ∀ s, (CalibrationTest.sample (CalibrationTest.link x y) s).Shows a ∨ (CalibrationTest.sample (CalibrationTest.link x y) s).Shows b

end

universe v

open MeasureTheory OAI.NumberTheory.Transcendence.Schanuel.CAT SurfaceEnergy in
/-- For reading claims on supports. A full-measure subset of
samples suffices, via a single self-map per probability space.
Universe for pad and arena points. -/
def MomentPin : Prop :=
  ∀ {S : Type v} [MeasurableSpace S] (μ : Measure S) [IsProbabilityMeasure μ]
    (p : S → Prop), (∀ᵐ s ∂μ, p s) →
    ∃ e : S → S, (∀ s, p (e s)) ∧ (∀ s, p s → e s = s) ∧
    ∀ {X : Type 1} [MetricSpace X] [Space X] [CompleteSpace X] (x : S → X),
      IsL1 μ x → IsL1 μ (x ∘ e) ∧ bary μ (x ∘ e) = bary μ x

/-- Macroscopic pad order, *Arithmetic estimates* §E8. -/
structure Ledger : Prop where
  core : Core
  robust : Robust
  nesting : Nesting
  intervals : Lens
  steps : BandStepComparison
  chord : ChordLaw
  disk : DiskLaw
  bary : BaryLaw.{v}
  momentPin : MomentPin.{v}
  smith : Numeric
  unscaled [Digit] (t : Therm) (I : Type) [Fintype I] [DecidableEq I] : Unscaled t I
  extra [Digit] {α : Type} (B : Batch α) [B.VanishingBatch] (t : Therm)
    (I : Type) [Fintype I] [DecidableEq I] :
    letI := core; Extra B t I

end OAI.NumberTheory.Transcendence.PeriodBounds.FullBand
