module

public import OAI.NumberTheory.Transcendence.PeriodBounds.OrbitSpeed.OrbitMeasurements
public import OAI.NumberTheory.Transcendence.PeriodBounds.SchwarzBounds.Schwarz

/-!
# The field of a polarized variation (*Arithmetic estimates* §G.9)

Here we isolate the fixed-parameter estimate: only the orbit speed
and `H` bounds on a line of nodes are used. We work with pure variations:
flat lattice with an integral basis, Hodge flags on its complexification,
a fixed signed Hermitian form, horizontality. We do not need an additional
reality condition on the Hodge decomposition.

Index the columns of an adapted frame by `n` (also used to index a lattice basis).
For pure weight `r`, a column of first-index `i` has type `(i,r-i)`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Vec
open Filter MeasureTheory OAI.NumberTheory.Transcendence.Schanuel CAT
open scoped Topology ComplexConjugate ENNReal Matrix.Norms.Frobenius
open SurfaceEnergy SurfaceMetric OAI.NumberTheory.Transcendence.MumfordTate.Spec OAI.NumberTheory.Transcendence.MumfordTate.H.VHS
open scoped UpperHalfPlane

variable {n : Type} [DecidableEq n] [Fintype n]

def Occurs (F : Filtration n) (i : ℤ) : Prop := F i ≠ F (i + 1)

/-- Passing from integral wire monodromy to label monodromy
(on real pairs, one for each wire). -/
def twin (g : Matrix n n ℤ) : Matrix (n × Bool) (n × Bool) ℤ :=
  mixMatrix Bool (g⁻¹).transpose

variable {S : Type} {p : ℍ → S}

/-- The family on a marked flat lattice; the flag map is only used
on the open upper half plane. Used for `p` a hyperbolic uniformization.
`ρ` is wire monodromy in complex notation. -/
structure PeriodFamily (ρ : deck p → Matrix n n ℤ)
    (B : Pairing n) (F : ℂ → Filtration n) : Prop where
  rep : IsIntegralRep ρ
  positive (z : ℂ) (hz : 0 < z.im) : B.Positive (F z)
  horizontal (z : ℂ) (hz : 0 < z.im) : Horizontal F z
  isom (d : deck p) : B.Isom ((ρ d).map Int.cast)
  equivariant (d : deck p) (z : ℍ) : F (d.val z) = push ((ρ d).map Int.cast) (F z)

variable [Digit] {A : Arena} {t : Therm}

/-- The state defined using any adapted Hodge-orthonormal frame. -/
def assign (B : Pairing n) (W : ℤ → ComplexState A t Unit) (F : Filtration n) : ComplexState A t n :=
  letI : Nonempty (ComplexState A t n) := ⟨StateSpace.cfamily (fun _ => W 0)⟩
  Classical.epsilon fun x => ∃ q g, IteratedPeriods.PolarizedFlagFrame B F q g ∧ x = (StateSpace.cfamily (W ∘ q)).wire g

def field (B : Pairing n) (W : ℤ → ComplexState A t Unit) (F : ℂ → Filtration n) (z : ℍ) :
    ComplexState A t n := assign B W (F z)

/-- Fixed-parameter input bounds. -/
structure Rated (P : PairGauge) (W : ℤ → ComplexState A t Unit) (B : Pairing n)
    (F : ℂ → Filtration n) (b h : ℝ) : Prop where
  b0 : 0 ≤ b
  h0 : 0 ≤ h
  node (z : ℍ) (i : ℤ) (hi : Occurs (F z) i) : (W i).Maxwell
  edge (z : ℍ) (i : ℤ) (hi : Occurs (F z) i) (hi' : Occurs (F z) (i+1)) :
    P.H (W i) (W (i+1)) ≤ h
  speed (z : ℍ) (q g) (hf : IteratedPeriods.PolarizedFlagFrame B (F z) q g) : OrbitBound (StateSpace.cfamily (W ∘ q)) b

variable [A.FlagInterpolation] [A.Fold] [A.Spry]

/-- Field estimates: same constants on every common band.
`price` is integrated cost; via pad energy this is actual
`J` (for any tariff). -/
structure Bill [TopologicalSpace S] [ChartedSpace ℂ S] [MeasurableSpace S]
    (g : ConformalMetric S) (ρ : deck p → Matrix n n ℤ) (y : ℍ → ComplexState A t n) (L e : ℝ) : Prop where
  house : StateSpace.House g (fun d => twin (ρ d)) y
  equivariant (d : deck p) (z : ℍ) : y (d.val z) = (y z).wire ((ρ d).map Int.cast)
  L0 : 0 ≤ L
  lipschitz : LipschitzWith L.toNNReal y
  energy : StateSpace.price p y ≤ e * g.area.real Set.univ
  finite (J : Region) :
    let f := fun z => (y z).restrict (J.all _)
    LipschitzWith L.toNNReal f ∧ A.price p f ≤ e * g.area.real Set.univ

structure AssignmentAt : Prop where
  context (g : Matrix n n ℤ) (hg : IsUnit g.det) (x : ComplexState A t n) :
    x.act ((twin g).map Int.cast) = x.wire (g.map Int.cast)
  choice {B : Pairing n} {F : Filtration n} (h : B.Positive F)
    {W : ℤ → ComplexState A t Unit} (hw : ∀ i, Occurs F i → (W i).Maxwell)
    {q g} (hf : IteratedPeriods.PolarizedFlagFrame B F q g) :
    assign B W F = (StateSpace.cfamily (W ∘ q)).wire g
  reframe {B B' : Pairing n} {F : Filtration n}
    (h : B.Positive F)
    {W : ℤ → ComplexState A t Unit} (hw : ∀ i, Occurs F i → (W i).Maxwell)
    (g : Mat n) (hg : IsUnit g) (hq : star g * B'.Q * g = B.Q)
    (h' : B'.Positive (push g F)) :
    assign B' W (push g F) = (assign B W F).wire g

def Estimates (C : ℝ) (d : ℕ) : Prop :=
  ∀ [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm} {P : PairGauge}, Matches P →
    ∀ {n : Type} [DecidableEq n] [Fintype n], Fintype.card n ≤ d →
    ∀ {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      [MeasurableSpace S] [BorelSpace S] {p : ℍ → S} {g : ConformalMetric S},
      Fleet .hyp p → Fits .hyp p g →
    ∀ {ρ : deck p → Matrix n n ℤ} {B : Pairing n} {F : ℂ → Filtration n},
      PeriodFamily ρ B F →
    ∀ {W : ℤ → ComplexState A t Unit} {b h}, Rated P W B F b h →
      Bill g ρ (field B W F) (C * b) (C * h)

class Variations : Prop where
  frame {n : Type} [DecidableEq n] [Fintype n] {B : Pairing n} {F : Filtration n} :
    B.Positive F → ∃ q g, IteratedPeriods.PolarizedFlagFrame B F q g
  occurs {n : Type} [DecidableEq n] [Fintype n]
      {B : Pairing n} {F : Filtration n} {q g} (hf : IteratedPeriods.PolarizedFlagFrame B F q g) (i : ℤ) :
    Occurs F i ↔ ∃ j, q j = i
  assignment [Digit] {A : Arena} [A.FlagInterpolation] [A.Fold] [A.Spry] {t : Therm}
      {n : Type} [DecidableEq n] [Fintype n] :
    AssignmentAt (A := A) (t := t) (n := n)
  uniform (d : ℕ) : ∃ C > 0, Estimates C d

end OAI.NumberTheory.Transcendence.PeriodBounds.Vec
