module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.FourierRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.LiftConstruction
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Tags
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.Tuning
public import OAI.NumberTheory.Transcendence.VolumeComparison.ArithmeticTests.ExpressionTests
public import OAI.NumberTheory.Transcendence.VolumeComparison.Volume.Deck
public import OAI.NumberTheory.Transcendence.VolumeComparison.TickLevel

/-!
# Deterministic amplified tests

*Arithmetic estimates* §13. Here composing:
* common-input (`Capsule`) approximation at job format;
* interpretation of amplified expressions, and optical volume-call identity;
* PPs, rows, pivot tests.

Uniform resources; at every index the exact prescriptions. DiskReturn-behaved
under phase variation and permutation-conjugacies, and arithmetic
bounds at all indices. A finite criterion: if each test reading agrees to a
sufficient tolerance (after cloud), then closeness of test distances.

Application to full K jobs (also with the lexical budgets, costs, etc.)
separate.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
open OAI.NumberTheory.Transcendence.Schanuel Presentation ShiftedLattice VolumeComparison Puiseux Filter Topology

variable {K : Type} [Field K]

/-- Fixed k,n job, liftWitness (approximation and warranties), sampling grid. -/
structure HodgeEstimate (K : Type) [Field K] where
  amp : FourierAmplification
  N : ℕ
  ε : ℝ
  M : ℕ
  width : ℕ
  D : ℕ
  k : ℝ
  hk : 2 ≤ k
  n : ℕ
  j : Job K
  radix : ℕ
  Z : Reg ℕ
  r : Rig K (j.X.prod Z)
  liftWitness : j.Capsule hk n radix N M width D ε r
  w : Board ℕ
  speed : w.Speed

namespace HodgeEstimate
variable (c : HodgeEstimate K)

abbrev d := stage c.hk c.n c.radix
abbrev level := tickLevel c.hk c.n
abbrev R := signal c.k c.n

abbrev a := c.j.toPrescribedBranch
abbrev full := c.a.hub c.w (c.j.X.prod c.Z)
abbrev cable := c.r.cable c.a c.w
abbrev wye := c.r.wye c.a c.w c.amp
abbrev count (v) := (c.wye v).count

/-- Arithmetic constants. -/
abbrev rows (M : ℕ) := 2*M+1
abbrev tags (M : ℕ) := rows M
abbrev format (N M L : ℕ) := M+4 + rows M + L + 2^M*N
abbrev overhead (N M L : ℕ) := LatticeExpression.fee (format N M L)
abbrev inflation (M : ℕ) := 2 * 2^M

/-- Presentation interpretation inputs. -/
structure PacketGrid [OperatorBounds] where
  F : Pod ℕ
  check : F.Check
  σ : K →+* ℂ
  view : c.j.View c.k c.n c.N F σ
  t : ℕ → Spin
  θ : Spin
  tendsto : Tendsto t F.b.U (𝓝 θ)

variable [ExpressionTests]

/-- The two row tests (equations may have no rows). -/
abbrev test (v) (i) := (c.wye v).test c.cable tick i

/-- Nonempty tests. Uses stack in place of empty equation system;
only nonempty systems can have nonzero coefficient. -/
abbrev label (v) (i) := (c.wye v).label c.cable tick i

variable [NumberField K]

structure Charges : Prop where
  count v : c.count v + 1 ≤ rows c.M
  columns v : Fintype.card (c.wye v).keel.C ≤ rows c.M
  tests (L : ℕ) :
    ∀ᶠ i in atTop, ∀ v, |v.getD 0| ≤ L * c.R →
      ∀ u, (c.test v i u).Format (c.level i) (overhead c.N c.M L)
  tags v i : c.r.Tagged c.a c.w i (c.wye v).keel.C c.k (tags c.M)
  full i s : c.j.Carries i s → ∀ v u q e,
    (s.dilate (inflation c.M)).Full ((c.test v i u).block q e)
  relabel i p p' : c.r.Over c.a i p p' → ∃ π,
    c.r.Via c.a c.w c.amp i p p' π ∧
      ∀ v u, (c.test v i u).Maps p p' (Rig.fork c.a c.w i π)
  inertia i σ :
    (c.r.Gates fun g => ∀ θ, (c.a.port σ θ).Qualified (g i)) →
      ∀ v u, (c.test v i u).Inert c.a.e c.a.S σ

variable [OperatorBounds] {c}

namespace PacketGrid

variable (e : PacketGrid c)
abbrev optic := c.r.optic c.a c.w c.amp e.F e.σ e.θ
abbrev ports := Rig.ports c.a e.σ e.t
abbrev score (x : ℝ) : ℂ := Real.exp x

abbrev reading (v : Option ℝ) (u : Bool) (i : ℕ) : ℝ :=
  (c.label v i u).reading score (e.ports i) (e.F.p i)

abbrev net (v : Option ℝ) (i : ℕ) : ℝ :=
  (c.wye v).weight fun u => e.reading v u i

structure Interpretation : Prop where
  scene : c.r.Scene c.a c.w c.amp e.F e.σ
  clean v : (c.wye v).Clean e.F.C e.ports score c.cable c.d
  semantics v : (c.wye v).sem e.F.C e.ports c.cable = e.optic.U v
  total v : OAI.Analysis.trim e.F.b.U (e.net v) = vol (e.optic.U v)
  difference v : Tendsto (fun i => e.net (some v) i - e.net none i) e.F.b.U (𝓝 (e.optic.read v))

end PacketGrid

/-- Finite set of shift queries, including the unshifted system. -/
def probes (s : Finset ℝ) (R : ℝ) :=
  insert none (s.image fun x => some (x*R))

/-- Agreement to τ R/P on each test, along a coupling of the cloud
indices. Can in particular use identical indices, or (if comparing via
real limits) the product filter. -/
def Match (e e' : c.PacketGrid) (s : Finset ℝ) (τ : ℝ) :=
  ∃ h : Filter (ℕ × ℕ), h.NeBot ∧
    Tendsto Prod.fst h e.F.b.U ∧ Tendsto Prod.snd h e'.F.b.U ∧
      ∀ v ∈ probes s c.R, ∀ u, ∀ᶠ z in h,
        |e.reading v u z.1 - e'.reading v u z.2| ≤ τ * (c.R / c.w.P)

end HodgeEstimate

/-- Finite test criterion, uniform at given rig budget and width. -/
def Detects (M w : ℕ) (ε : ℝ) (s : Finset ℝ) (τ : ℝ) :=
  ∀ {K : Type} [Field K] [NumberField K] [ExpressionTests] [OperatorBounds]
      (c : HodgeEstimate K) (e e' : c.PacketGrid),
    c.M ≤ M → c.width ≤ w → HodgeEstimate.Match e e' s τ →
      e.optic.Close e'.optic c.R ε

class AmplifiedTests : Prop where
  charges [ExpressionTests] {K : Type} [Field K] [NumberField K] (c : HodgeEstimate K) :
    c.Charges
  sound [ExpressionTests] [OperatorBounds] {K : Type} [Field K] [NumberField K]
      (c : HodgeEstimate K) (e : c.PacketGrid) :
    e.Interpretation
  detects (M w : ℕ) (ε : ℝ) (S : Set ℝ) :
    0 < ε → Set.Icc (-(2*(w : ℝ))) (2*w) ⊆ closure S →
      ∃ (s : Finset ℝ) (τ : ℝ), (s : Set ℝ) ⊆ S ∧ 0 < τ ∧ Detects M w ε s τ

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates
