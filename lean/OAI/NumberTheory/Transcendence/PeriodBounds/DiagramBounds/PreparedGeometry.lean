module

public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.OperandFormat
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ThermalScales
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.ThermalRealization
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.OutputLayout
public import OAI.NumberTheory.Transcendence.PeriodBounds.DiagramBounds.Excess
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.FourierGates.ArrayRecovery

/-! Geometry output of arithmetic preparation. -/

@[expose] public noncomputable section

open OAI.Analysis.Harmonic

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds

open OAI.NumberTheory.Transcendence.Schanuel Presentation CAT FourierGates VolumeComparison

/-- ArithmeticPlans for given scale, mode schedule, and replica exponent. -/
abbrev counter (k : ℝ) (M : ℕ → Reg ℕ) (n : ℕ) : ArithmeticPlans ℕ :=
  ⟨k, pageLen Nat.succ n, M n⟩

variable [Digit] {P : SeedTable} {Y : Type} [AddCommGroup Y] [Alphabet Y]
    {k : ℝ} {K : Type} [Field K]

variable (ℓ : PrescribedBranch K) (σ : K →+* ℂ)
    {M : ℕ → Reg ℕ}
    (g : ∀ n, (counter k M n).GateEvaluation P (Fleet Bool K))
    (d : SeedPreparation P Y) (q : Probe Y) (J t : ℝ)

abbrev job (n : ℕ) : Job K :=
  render (counter k M n) ℓ (g n) d q J t

variable [OriginalSpaceLaws]
    {c : GateScale k} [c.fuel.Policy] [Fact (FlagTests.FlagTemplateLaws c.fuel.C)]
    (I : c.fuel.SynchronizedShift c.fuel.A)

def act (θ : Spin) : (fest I M).Acts P :=
  fun n z => ℓ.play c.pod.b σ (fun _ => θ) _ (g n z)

abbrev Aface (n : ℕ) (θ : Spin) : (fest I M).hall d n :=
  AuxiliaryCompletion.put c.fuel.Bin ((job ℓ g d q J t n).faceA c.pod σ (fun _ => θ))
abbrev Dface (n : ℕ) (θ : Spin) : (fest I M).hall d n :=
  AuxiliaryCompletion.put c.fuel.Bin ((job ℓ g d q J t n).faceD c.pod σ (fun _ => θ))

local notation "r" => fest I M

lemma Aface_eq (n : ℕ) (θ : Spin) :
    Aface ℓ σ g d q J t I n θ =
    (r).serve (act ℓ σ g I θ) d.meal n :=
  congrArg (AuxiliaryCompletion.put c.fuel.Bin) (ArithmeticPlans.eval_render ((r).K n) c.fuel.C
    (ℓ.play c.pod.b σ (fun _ => θ)) (g n) d.meal)

lemma Dface_eq (n : ℕ) (θ : Spin) :
    Dface ℓ σ g d q J t I n θ =
    (r).score d J t n q := by
  refine Eq.trans ?_ ((heated I M).reference d (act ℓ σ g I θ) J t n q)
  exact congrArg (AuxiliaryCompletion.put c.fuel.Bin) (ArithmeticPlans.eval_render ((r).K n) c.fuel.C
    (ℓ.play c.pod.b σ (fun _ => θ)) (g n) (d.ref q J t))

variable (y : ℂ → c.fuel.A Y)

/-- Distance to the unclipped geometric target at the current cast, in macro units.
Target uses the cast's representative of each value. -/
def charge (b : (r).Cast) (θ : Spin) :=
  dist (Aface ℓ σ g d q J t I b.n θ)
    ((r).target d J b (y (rim (ℓ.S true) (θ true)))) / uMac k b.n

/-- Geometry conclusions at one cast. -/
structure Shines (L C' ε δ : ℝ) (b : (r).Cast) : Prop where
  hp : Excess (hue Bool) (charge ℓ σ g d q J t I y b) (ε/2) δ
  continuous : Continuous (charge ℓ σ g d q J t I y b)
  disc : ∃ f : ℂ → (r).hall d b.n, @Job.Disc _ _ _ (job ℓ g d q J t b.n) c.pod σ c.fuel.Bin
    (show Mask.Full c.fuel.Bin from inferInstance) k b.n C' L ε
    (q.sought k t (y 0)) f

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.DiagramBounds
