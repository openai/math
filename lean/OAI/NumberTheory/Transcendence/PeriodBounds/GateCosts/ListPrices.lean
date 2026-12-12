module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TapPrices
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitConstants
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SiteCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.BitCosts
public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.Measurements

/-!
# List prices

*Arithmetic estimates* (also *p-adic Schanuel*) §F3: phases on a ghost, tiny regime.
Even with relaxed site dependence for the latter.
Continuity and the bounded holomorphic SL₂ variant.

Ghost = page built from a finite alphabet.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open OAI.NumberTheory.Transcendence.Schanuel Circuit Presentation ComplexGL Shear Filter Topology Metric
open scoped Matrix.Norms.L2Operator BigOperators

section
variable (F : ThermalInput) (n : ℕ) (A Q : Type) [Fintype A] [DecidableEq A] [Nonempty A]
  [Fintype Q] [DecidableEq Q] [Nonempty Q]
local notation "PA" => F.page n A
local notation "PQ" => F.page n Q

/-- Phase for frequencies w and argument z. More generally supply any field p,
as for our phase meter application. -/
def song {A Q : Type} [Finite A] [Nonempty A] [Fintype Q] [DecidableEq Q] [Nonempty Q]
    (p : F.ι → A → Q → ℂ) : Tube (F.page n A ◇ F.page n Q) :=
  mail (fun i => wave fun q => F.k * p i.1 (i.2.1 i.2.2) q)

def score {A Q : Type} [Finite A] [Nonempty A] [Finite Q] [Nonempty Q]
    (p : F.ι → A → Q → ℂ)
    (i : F.ι) (v : F.page n A i × F.page n Q i) : ℂ :=
  ∑ j, F.k * p i (v.1 j) (v.2 j)

def rms {A Q : Type} [Fintype A] [Fintype Q] (p : A → Q → ℂ) : ℝ :=
  √(𝔼 v : A × Q, ‖p v.1 v.2‖^2)

def rmsRe {A Q : Type} [Fintype A] [Fintype Q] (p : A → Q → ℂ) : ℝ :=
  √(𝔼 v : A × Q, (p v.1 v.2).re^2)

/-- Pair with opposite frequencies on the bit. -/
def duo {Q : Type} (w : Q → ℂ) (q : Q × Bit) : ℂ :=
  if q.2 = 0 then w q.1 else - w q.1

variable [InterpolationSystem] [Digit] [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
local notation "Raw" => Dome F.C F.Bin

/-- Inputs for the local continuity bound (all endpoints with taps). -/
def duoSet (R : ℝ) : Set (Raw (F.page n (A × Q))) :=
  {a | ∃ l u : ℝ, ∃ x : Raw PA, |l| ≤ R ∧ |u| ≤ R ∧ DigitWindows l x ∧
    a = run (F.zipG n A Q) (x ⊠ quantumWire F n Q u)}

structure PhaseGateBounds : Prop where
  diagonal (p : F.ι → A → Q → ℂ) : song F n p = bend (score F n p)
  phase (p : F.ι → A → Q → ℂ) (i) :
    drift (song F n p) i ≤ F.unit n * (√2 * rmsRe (p i)) ∧ rmsRe (p i) ≤ rms (p i)
  song_light (p : A → Q → ℂ) :
    Light (song F n fun _ => p) ∧ peak (song F n fun _ => p) ≤ F.unit n * (√2 * rmsRe p)
  counts (w : Q → ℂ) :
    CuspComparison.EvenList w ↔
      ∀ v, Nat.card {q // w q = v} = Nat.card {q // w q = -v}
  pairs (w : Q → ℂ) (s : CuspComparison.EvenList w) :
    ∃ e : Equiv.Perm (Q × Bit), ∀ q, w (e q).1 = duo w q
  cancel (w : F.ι → Q → ℂ) (s : ∀ i, CuspComparison.EvenList (w i))
    (z : F.ι → A → ℂ) (u : ℝ) (x : Raw PA) :
    let g := song F n fun i => CuspComparison.tone (z i) (w i)
    let h := song F n fun i => CuspComparison.tone (z i) (duo (w i))
    BoundedSurj g → BoundedSurj h ∧ fare (x ⊠ quantumWire F n (Q × Bit) u) h = fare (x ⊠ quantumWire F n Q u) g
  light (B : ℝ) (g : F.ι → A → ComplexGL Q) : (∀ i, g i ∈ GateNormBall B) → Light (array n g)
  modest (R : ℝ) : Modest (duoSet F n A Q R) (Low.s R / F.k)

end

structure Ripple (δ B : ℝ) (g : ℂ → ComplexGL Bit) : Prop where
  holo : DifferentiableOn ℂ (fun z => (g z).val) (ball 0 δ)
  det : ∀ z ∈ ball 0 δ, (g z).val.det = 1
  zero : g 0 = 1
  bound : (∀ z ∈ ball 0 δ, ‖(g z).val‖ ≤ B) ∨
    (∀ n : ℕ, ‖(n.factorial : ℂ)⁻¹ • iteratedDeriv n (fun z => (g z).val) 0‖ ≤ B / δ^n)

structure Notes (r b δ B C T : ℝ) [InterpolationSystem] [Digit] {F : ThermalInput}
    [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] (n : ℕ) (Q : Type)
    [Fintype Q] [DecidableEq Q] [Nonempty Q] (u : ℝ) {X : Safe F.b.arch}
    (x : Dome F.C F.Bin X) : Prop where
  tiny (a : ℝ) (ha : b ≤ a) (w : F.ι → Q → ℂ) (hw : ∀ i q, ‖w i q‖ ≤ B)
    (s : ∀ i, CuspComparison.EvenList (w i)) (z : Lane F n X → ℂ)
    (hz : ∀ j, ‖z j‖ ≤ Real.exp (-a * F.k)) :
    Paid x (quantumWire F n Q u) (fun j => wave fun q => F.k * (z j * w j.1 q))
      (C * Real.exp (-r * a))
  band (a : ℝ) (ha : b ≤ a) (hat : T ≤ a * F.k)
    (g : F.ι → Q → ℂ → ComplexGL Bit) (h : ∀ i q, Ripple δ B (g i q))
    (y : Lane F n X → ℂ)
    (hy : ∀ j, ‖y j‖ ≤ F.k * Real.exp (-a * F.k)) :
    F.k * Real.exp (-a * F.k) < δ ∧
      Paid x (quantumWire F n (Q × Bit) u) (fun j => block fun q => g j.1 q (y j))
        (C * Real.exp (-r * a))

structure DiagonalGateBounds : Prop where
  phaseGateBounds [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
    (n : ℕ) (A Q : Type) [Fintype A] [DecidableEq A] [Nonempty A]
    [Fintype Q] [DecidableEq Q] [Nonempty Q] :
    PhaseGateBounds F n A Q
  decay (R : ℝ) {b δ : ℝ} (hb : 0 < b) (hd : 0 < δ) {B : ℝ} (hB : 1 ≤ B) :
    ∃ r C T : ℝ, 0 < r ∧ 1 ≤ C ∧
      ∀ [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)] [F.MatchedTemperature]
        (n : ℕ) (Q : Type) [Fintype Q] [DecidableEq Q] [Nonempty Q]
        {l u : ℝ} {X : Safe F.b.arch} {x : Dome F.C F.Bin X},
        |l| ≤ R → |u| ≤ R → DigitWindows l x → Notes r b δ B C T n Q u x

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
