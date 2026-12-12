module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.SurfaceFamilies
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.CoverSampling


@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Archipelago

open Set Filter OAI.NumberTheory.Transcendence.Schanuel CAT SurfaceMetric
open scoped Topology ENNReal

universe u

variable {I : Type} {b : I → CappedSurface} {A B : CappedSurface}

/-- Finite monodromy presentation over one component. -/
structure GateAmplification (B : CappedSurface) (X : Type u) [MetricSpace X] [WSpace X] where
  U : Type
  [top : TopologicalSpace U]
  [chart : ChartedSpace ℂ U]
  [surface : IsSurface U]
  p : U → B.S
  reg : Reg p
  hol : Hol p
  ρ : deck p →* (X ≃ᵢ X)
  preserves : ∀ γ, WMap (ρ γ)
  finite : (range (ρ : deck p → X ≃ᵢ X)).Finite

attribute [instance] GateAmplification.top GateAmplification.chart GateAmplification.surface

variable {X : Type u} [MetricSpace X] [WSpace X]

/-- Trivialization; as GeometricSystem. -/
structure Rig (m : GateAmplification B X) (D : Ferry A B) where
  nonempty : Nonempty A.S
  frame : A.S → m.U → X ≃ᵢ X
  const : ∀ t x, D.base t = m.p x → ∀ᶠ z in 𝓝 (t,x),
    D.base z.1 = m.p z.2 → frame z.1 z.2 = frame t x
  compat : ∀ (γ : deck m.p) t x, D.base t = m.p x →
    frame t (γ.val x) * m.ρ γ = frame t x
  w : ∀ t x, D.base t = m.p x → WMap (frame t x)

def Rig.vessel {m : GateAmplification B X} {D : Ferry A B} (r : Rig m D) : GeometricSystem m.ρ where
  T := A.S
  nonempty := r.nonempty
  b := D.base
  finite := D.fin
  cap := A.c
  frame := r.frame
  const := r.const
  compat := r.compat
  w := r.w

/-- Cost convention on one component, when field eligible (`Cargo`). -/
def GateAmplification.Cost [Space X] (m : GateAmplification B X) (u : m.U → X) (J : ℝ≥0∞) : Prop :=
  ∃ (v : GeometricSystem m.ρ) (H : v.cap.X → X), v.Carries u H ∧ v.toll H = J

/-- Present a trivializer on the whole surface.
Break it up according to which part of the base each point
lies over, and give the trivialization as usual on each part.
`Reality.split` to break up the ferry.

Usually used with a common degree, but allows any degree distribution. -/
structure ComponentCosts (m : ∀ i, GateAmplification (b i) X) (Q : Pack b B) (F : Ferry A B) where
  a : I → CappedSurface
  P : Pack a A
  f : ∀ i, Ferry (a i) (b i)
  across : Across P Q f F
  rig : ∀ i, Rig (m i) (f i)

namespace ComponentCosts

variable {m : ∀ i, GateAmplification (b i) X} {Q : Pack b B} {F : Ferry A B}

structure Carries (v : ComponentCosts m Q F) (u : ∀ i, (m i).U → X) (H : A.c.X → X) : Prop where
  hold : Hold H
  value : ∀ i t x, (v.f i).base t = (m i).p x →
    H (A.c.ι ((v.P.shunt i).base t)) = (v.rig i).frame t x (u i x)

/-- Over a deck symmetry, a change of frame (given on each piece). -/
def Change (v : ComponentCosts m Q F) (δ : deck F.up) (g : A.c.X → X ≃ᵢ X) : Prop :=
  ∀ i, ∃ e : deck (v.f i).up,
    (∀ y, δ.val ((v.P.shunt i).up y) = (v.P.shunt i).up (e.val y)) ∧
    CoverSamplingLaws.Gauge (v.rig i).vessel e.val (g ∘ (v.P.shunt i).up)

structure Action (v : ComponentCosts m Q F) : Prop where
  extendsDeck (γ : deck F.base) : ∃ δ : deck F.up, ∀ t, δ.val (A.c.ι t) = A.c.ι (γ.val t)
  gauge (δ) : ∃! g, v.Change δ g
  one : v.Change 1 (fun _ => 1)
  mul {δ ε g h} : v.Change δ g → v.Change ε h →
    v.Change (δ*ε) (fun y => g (ε.val y) * h y)
  valid {δ g} : v.Change δ g → IsLocallyConstant g ∧ ∀ y, WMap (g y)
  field {δ g} : v.Change δ g → ∀ {u H}, v.Carries u H → ∀ y, H (δ.val y) = g y (H y)
  solution {δ g} (hg : v.Change δ g)
      {ι : Type} [Finite ι] {P : ι → Port A.c.X} (legal : Legal P)
      {a : ι → X} (σ : Equiv.Perm ι)
      (disks : ∀ i, δ.val '' (P i).disk = (P (σ i)).disk)
      (data : ∀ i, g (P i).center (a i) = a (σ i)) :
    ∀ {L}, Filled P a L → ∀ y ∈ bay P, L (δ.val y) = g y (L y)

variable [Space X]

structure Totals (v : ComponentCosts m Q F) (u : ∀ i, (m i).U → X) : Prop where
  eligible : (∃ H, v.Carries u H) ↔ ∀ i, ∃ J, (m i).Cost (u i) J
  toll {d} (hd : 0 < d) (h : Degree F d) {J : I → ℝ≥0∞} (hc : ∀ i, (m i).Cost (u i) (J i)) {H} :
    v.Carries u H → cost H / d = ∑' i, J i

end ComponentCosts

namespace GateAmplification

variable (m : GateAmplification B X)

def roof (r : Roof m.p) : CappedSurface where
  S := r.T
  c := r.cap

/-- Two pins supplementing the original connected-base Cargo/CoverSamplingLaws. -/
structure Pins : Prop where
  roofed (r : Roof m.p) (h : r.ψ.ker ≤ m.ρ.ker) :
    ∃ F : Ferry (m.roof r) B, F.base = r.b ∧
      ∃ rig : Rig m F, ∀ x, rig.frame (r.q x) x = 1
  one (w : GeometricSystem m.ρ) : CoverSamplingLaws.Gauge w id (fun _ => 1)
  mul (w : GeometricSystem m.ρ) {δ ε g h} : CoverSamplingLaws.Gauge w δ g → CoverSamplingLaws.Gauge w ε h →
    Continuous ε → CoverSamplingLaws.Gauge w (δ ∘ ε) (fun y => g (ε y) * h y)

end GateAmplification

structure Conclusion [Space X] (m : ∀ i, GateAmplification (b i) X) (Q : Pack b B) : Prop where
  good : ∃ (d : ℕ) (_ : 0 < d) (A : CappedSurface) (F : Ferry A B),
    Degree F d ∧ Nonempty (ComponentCosts m Q F) ∧
    IsCoveringMap F.base ∧ Function.Surjective F.base
  totals {A : CappedSurface} {F : Ferry A B} (v : ComponentCosts m Q F) (u : ∀ i, (m i).U → X) :
    (∀ i, Equivariant (m i).ρ (u i)) → v.Totals u
  action {A : CappedSurface} {F : Ferry A B} (v : ComponentCosts m Q F) : v.Action

structure Claims : Prop where
  pins {X : Type u} [MetricSpace X] [WSpace X] {B : CappedSurface} (m : GateAmplification B X) : m.Pins
  conclude {X : Type u} [MetricSpace X] [WSpace X] [Space X] [Nonempty X]
    [CompleteSpace X] [DiskSpace X] [PureSpace X]
    {I : Type} [Finite I] {b : I → CappedSurface} {B : CappedSurface}
    (m : ∀ i, GateAmplification (b i) X) (Q : Pack b B) : Conclusion m Q

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricVelocity.Archipelago
