module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CentroidCosts.BottomRays
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.OriginalSpaces
public import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.ThetaMatrix
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CuspCorrection
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.FieldRecovery.SurfaceMetrics


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp

open OAI.NumberTheory.Transcendence.Schanuel Circuit CAT
open ThetaGates GateCosts SurfaceMetric SurfaceEnergy
open Filter Set
open scoped MatrixGroups UpperHalfPlane Topology NNReal

variable {l : ThetaGates.Level}

structure Comb (l : ThetaGates.Level) where
  b : ℕ
  j : ℕ
  hb : b = 2 ∨ b = 5
  mesh : b ^ j = l.M

namespace Comb

variable (m : Comb l)

instance : NeZero m.b := ⟨by rcases m.hb with h|h <;> omega⟩

abbrev Pos := Bool × Fin m.j
abbrev Message := m.Pos → Fin m.b

def addr : m.Message ≃ l.F :=
  (Equiv.curry ..).trans <|
    Equiv.piCongrRight fun _ => finFunctionFinEquiv.trans <|
      (finCongr m.mesh).trans (ZMod.finEquiv _).toEquiv

def depth (i : m.Pos) : ℕ := m.j - i.2.val

def wt (i : m.Pos) : ℝ := ((m.b : ℝ) ^ m.depth i)⁻¹

abbrev Hot (s : Finset m.Pos) := {i // i ∈ s} → Fin m.b
abbrev Cold (s : Finset m.Pos) := {i // i ∉ s} → Fin m.b

def deal (e : Equiv.Perm l.F) (s : Finset m.Pos) : m.Hot s × m.Cold s ≃ l.F :=
  (Equiv.piEquivPiSubtypeProd _ _).symm.trans (m.addr.trans e)

def wipe (e : Equiv.Perm l.F) (i : m.Pos) (x : l.F) : l.F :=
  e (m.addr (Function.update (m.addr.symm (e.symm x)) i 0))

end Comb

/-- Both monodromies killed. -/
def CuspControl {R : SurfaceMetric.LevelThreeModel} (r : SurfaceMetric.Roof R.p) (b : ThetaGates.Frame) (w : l.Half) : Prop :=
  ∀ γ ∈ R.kernel r, l.TrivialMonodromy b w γ.val

/-- Coverage of Comb positions/rates. The mesh uses integer
positions even with shift, as in `coord`. -/
def Positions (m : Comb l) : Prop :=
  (∀ a x, digit (m.addr a) x =
    ∑ i : Fin m.j, ((a (x,i)).val : ℝ) * m.b ^ i.val) ∧
  (∀ (r : l.Rates) (i : m.Pos) (u v : m.Message),
    (∀ j, j ≠ i → u j = v j) →
    ∀ z, |r.r (r.e (m.addr u)) z - r.r (r.e (m.addr v)) z| ≤ 500 * m.wt i) ∧
  (∀ i, 0 < m.wt i) ∧ (∑ i, m.wt i) ≤ 2

section
variable [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
  (n : ℕ)

variable (l) in
def bar (t : ℝ) (D : ℝ≥0) : Dome F.C F.Bin (F.page n l.GridCoordinate) :=
  reader F n l.F l.Wire (-D) t 1

def pieces (m : Comb l) (D : ℝ≥0) (e : Equiv.Perm l.F)
    (s : Finset m.Pos) : Dome F.C F.Bin (F.page n l.GridCoordinate) :=
  run (F.zipG n l.F l.Wire) (F.display n (m.deal e s)
    (F.flask n _ (-D) 1) (F.flask n _ (-D) 0) ⊠ quantumWire F n _ 1)

local notation "State" => Dome F.C F.Bin (F.page n l.GridCoordinate)

def plunge (p : l.GridCoordinate → ℝ) (D : ℝ≥0) (t : ℝ) : State :=
  run (ride F n (ComplexGL.wave fun z => (t : ℂ) * p z)) (bar l F n 1 D)

def costate (r : l.Rates) (z : l.GridCoordinate) : ℝ := r.r z.1 z.2

def screw (r : l.Rates) : ℝ≥0 → ℝ → State := plunge F n (costate r)

def costate' (m : Comb l) (r : l.Rates) (i : m.Pos) (z : l.GridCoordinate) : ℝ :=
  r.r (m.wipe r.e i z.1) z.2

def PhasePathEstimate (m : Comb l) (r : l.Rates) (D : ℝ≥0) (line : Line State) (i : m.Pos) : Prop :=
  let c := F.unit n / F.k * 1000 * m.wt i
  ∃ shadow : Line State,
    (∀ t, shadow t = plunge F n (costate' m r i) D t) ∧
    (∀ t, 0 ≤ t → dist (shadow t) (line t) ≤ t * c) ∧
    (∀ x y, |(line.pos.bus x - line.pos.bus y) -
      (shadow.pos.bus x - shadow.pos.bus y)| ≤ dist x y * c) ∧
    ∀ s, dist (pieces F n m D r.e s) (pieces F n m D r.e (insert i s)) ≤ F.unit n * 2 ∧
      shadow.pos.bus (pieces F n m D r.e s) =
        shadow.pos.bus (pieces F n m D r.e (insert i s))

/-- *p-adic Schanuel* too: digit Busemann increments in cusp coordinates. -/
def PhaseCostBound (m : Comb l) : Prop :=
  ∀ (r : l.Rates) (D : ℝ≥0),
    pieces F n m D r.e ∅ = bar l F n 0 D ∧
    pieces F n m D r.e Finset.univ = bar l F n 1 D ∧
    ∃ line : Line (Dome F.C F.Bin (F.page n l.GridCoordinate)),
      (∀ t, line t = screw F n r D t) ∧ line 0 = bar l F n 1 D ∧
      line.speed ≤ 200 * (F.unit n / F.k) ∧
      (dist (bar l F n 0 D) (bar l F n 1 D))^2 =
        F.unit n ^ 2 * (2 * Real.log l.M) ∧
      (∀ i, PhasePathEstimate F n m r D line i) ∧
      (∀ (s : Finset m.Pos) (i : m.Pos),
        |line.pos.bus (pieces F n m D r.e s) -
         line.pos.bus (pieces F n m D r.e (insert i s))| ≤
        (F.unit n ^ 2 / F.k) * 2000 * m.wt i) ∧
      |line.pos.bus (bar l F n 0 D) - line.pos.bus (bar l F n 1 D)| ≤
        (F.unit n ^ 2 / F.k) * 4000

variable (l) in
/-- Flat state invariance. Both equivalences registered in Lemma F.17
and arbitrary controlled unitaries on the output. -/
structure CuspInputEstimates : Prop where
  input (b b' : ThetaGates.Frame) (w : l.Half) (γ : SL(2,ℤ)) (h : refract γ b = b') :
    ∃ U : ComplexGL l.GridCoordinate, U.val = l.input b b' w γ ∧
      ∀ t D, run (ride F n U) (bar l F n t D) = bar l F n t D
  output (b b' : ThetaGates.Frame) (γ : SL(2,ℤ)) (h : refract γ b = b') D :
    let p := l.faceChange b b' γ
    run (F.mapG n p) (bar l F n 1 D) = bar l F n 1 D ∧
    ∃ U : ComplexGL l.GridCoordinate, U.val = ThetaGates.perm p ∧
      ride F n U = F.mapG n p
  all_unitaries (g : l.F → ComplexGL l.Wire) (h : ∀ f, ComplexGL.Uni (g f)) D :
    travel g (bar l F n 1 D) = bar l F n 1 D
  /-- Equivariance of gate × input, in particular on Γ(3). -/
  routed (b b' : ThetaGates.Frame) (w w' : l.Half) (γ : SL(2,ℤ))
    (h : refract γ b = b') (τ : ℍ) (g g' : l.F → ComplexGL l.Wire)
    (h0 : ∀ f, (g f).val = l.gate b w τ f)
    (h1 : ∀ f, (g' f).val = l.gate b' w' (γ • τ) f) (t D) :
    run (F.mapG n (l.faceChange b b' γ)) (travel g (bar l F n t D)) =
      travel g' (bar l F n t D)

structure Steady {S : Type} [t : TopologicalSpace S] [ChartedSpace ℂ S]
    {X : Type*} [MetricSpace X] {I : Type*} (ψ : I → S → X) : Prop where
  holds (i : I) : Hold (ψ i)
  charts (c : Tile S) (z : ℂ) (hz : z ∈ c.source) :
    ∃ U ∈ 𝓝 z, ∃ L α : ℝ≥0, 0 < α ∧ ∀ i, HolderOnWith L α (ψ i ∘ c) U
  oscillation : ∃ L, ∀ i x y, dist (ψ i x) (ψ i y) ≤ L
  bound (m : MetricSpace S) (h : t = m.toUniformSpace.toTopologicalSpace) :
    letI := m.replaceTopology h
    Tame S → ∃ L α : ℝ≥0, 0 < α ∧ ∀ i, HolderWith L α (ψ i)

/-- Cheap extension across cusps. Uniform local Hölder in charts. Costs in
native units, multiplied through by the degree instead of divided. -/
def Ports {R : SurfaceMetric.LevelThreeModel} (r : SurfaceMetric.Roof R.p) (H C C' : ℝ) (b : ThetaGates.Frame) (l : ThetaGates.Level) :
    Prop :=
  ∃ ψ : ℝ≥0 → r.cap.X → Dome F.C F.Bin (F.page n l.GridCoordinate),
    Steady ψ ∧
    (∀ D (τ : ℍ), inCore H τ →
      ∀ w (g : l.F → ComplexGL l.Wire), (∀ f, (g f).val = l.gate b w τ f) →
        ψ D (r.cap.ι (r.q τ)) = travel g (bar l F n 0 D)) ∧
    ∀ D, cost (ψ D) ≤ ENNReal.ofReal
      (F.unit n ^ 2 * Nat.card (deck r.b) * (C / F.k + C' / F.k ^ 2))

end

/-- Diagonal rate bill also quoted by *p-adic Schanuel*. -/
class CuspPhaseLaws : Prop where
  wet : InterpolationSystem
  positions {l : ThetaGates.Level} (m : Comb l) : Positions m
  cents [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    [F.MatchedTemperature] (n : ℕ) {l : ThetaGates.Level} (m : Comb l) : PhaseCostBound F n m

/-- Cusp setup and energy estimate. -/
class Coupon : Prop where
  wet : InterpolationSystem
  reef : Nonempty SurfaceMetric.LevelThreeModel
  gates {l : ThetaGates.Level} (b : ThetaGates.Frame) (w : l.Half) (τ : ℍ) :
    ∃ g : l.F → ComplexGL l.Wire, (∀ f, (g f).val = l.gate b w τ f) ∧
      (ComplexGL.block g).val = l.total b w τ
  flat [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
    [F.MatchedTemperature] (n : ℕ) (l : ThetaGates.Level) : CuspInputEstimates l F n
  deep (R : SurfaceMetric.LevelThreeModel) {l : ThetaGates.Level} (b : ThetaGates.Frame) (w : l.Half) :
    ∃ r : Roof R.p, CuspControl r b w ∧ R.Deep r l.den
  weld :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ H, ∃ C' : ℝ, 0 ≤ C' ∧
      ∀ [InterpolationSystem] [Digit] (F : ThermalInput) [F.Policy] [Fact (PeriodBounds.FlagTests.FlagTemplateLaws F.C)]
        [F.MatchedTemperature] (n : ℕ)
        (R : SurfaceMetric.LevelThreeModel) (r : Roof R.p)
        (l : ThetaGates.Level) (_ : Comb l) (b : ThetaGates.Frame) (w : l.Half),
        CuspControl r b w → Ports F n r H C C' b l

end OAI.NumberTheory.Transcendence.PeriodBounds.CuspComparison.LocalCusp
