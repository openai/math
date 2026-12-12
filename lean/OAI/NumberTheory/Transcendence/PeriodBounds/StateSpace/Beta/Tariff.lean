module

public import OAI.NumberTheory.Transcendence.PeriodBounds.StateSpace.Action
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.PolynomialGrowth
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MetricMesh.ChartLifts
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.MeshCosts.MeshCosts

/-!
# StateSpace and finite-wire tariffs

Definitions for *Arithmetic estimates* §E.9.

* `Expo` bundles a domain, either smooth (`SurfaceMetric.Coast`) or PL (triangle surface).
* `Arena.tariff` and `StateSpace.tariff` select primitives. We specify a suitable
  pad primitive by the desired invariance and convergence of costs on
  fields with integral monodromy.
* `Hosts` is a field condition, `total` the corresponding cost using this
  choice of primitive. For the smooth case spellings are `House`, `price`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds

open SurfaceMetric SurfaceEnergy SurfaceEnergy.MetricMesh
open scoped NNReal

/--
* GeometricPeriods: smooth surfaces, closed or hyperbolic with cusps (`SurfaceMetric.Coast`).
* Stage: triangle surfaces.

Connected surfaces; disconnected domains read on each component.
-/
inductive Expo {T S : Type} [TopologicalSpace T] [TopologicalSpace S]
    (p : T → S) where
  | shore [ChartedSpace ℂ S] [IsSurface S] [MeasurableSpace S] [BorelSpace S]
      [ChartedSpace ℂ T] [IsSurface T]
      (g : ConformalMetric S) (hp : Coast g p)
  | stage [T2Space S] (hp : Reg p)
      {ι : Type} [Finite ι] (M : Mesh ι) (g : Cloth ι) (q : ι → ℂ → S) (ℓ : ι → ℂ → T)
      (hM : M.Closed) (hg : g.Smooth)
      (hq : M.Presents q) (hℓ : Lifts q p ℓ)

namespace Expo

variable {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S}
variable {X : Type*} [MetricSpace X]

/-- Parameters of a (uniform) bound on field regularity. -/
abbrev Budget : Expo p → Type :=
  rec (motive := fun _ => Type) (fun _ _ => Depth S) (fun _ _ _ _ _ _ _ _ _ _ _ => ℝ≥0)

abbrev Span : (Ω : Expo p) → Ω.Budget → (T → X) → Prop :=
  rec (motive := fun Ω => Ω.Budget → (T → X) → Prop)
    (fun g _ d f => Depth.Span d g p f)
    (fun _ _ _ _ _ _ ℓ _ _ _ _ d f => FaceLip d (fun i => f ∘ ℓ i))

/-- Intended for equivariant fields with a `Span` bound, deck changes preserving
the form. -/
abbrev J : Expo p → Form X → (T → X) → ℝ :=
  rec (motive := fun _ => Form X → (T → X) → ℝ)
    (fun _ _ B f => B.J p f)
    (fun _ _ _ M g _ ℓ _ _ _ _ B f => B.meshJ M g (fun i => f ∘ ℓ i))

end Expo

end OAI.NumberTheory.Transcendence.PeriodBounds

namespace OAI.NumberTheory.Transcendence.PeriodBounds.Arena

open OAI.NumberTheory.Transcendence.Schanuel.Circuit SurfaceMetric SurfaceEnergy
variable [Digit]

/-- Each supported wire space satisfies `SurfaceEnergy.PureSpace` (hole cost structure;
not related to purity of individual states in *Arithmetic estimates* §D.9). -/
class Spry (A : Arena) : Prop where
  space (X : Type) [Alphabet X] : PureSpace (A X)

attribute [instance] Spry.space

section
variable {A : Arena} {X : Type}

structure IsTariff (B : Form (A X)) : Prop where
  valid : B.Valid
  symmetry (e : Equiv.Perm X) : B.MapsTo B (run e)
end

/-- Used under `[Alphabet X]` and with pure spaces. Like the cost,
totalized. -/
def tariff (A : Arena) (X : Type) : Form (A X) :=
  letI : Nonempty (Form (A X)) := ⟨⟨fun _ _ => 0⟩⟩
  Classical.epsilon IsTariff

variable (A : Arena) {X : Type}
  {T S : Type} [TopologicalSpace T]

/-- Ready for monodromy and regularity tests—the `P` argument
is the field regularity condition, as in `House`. -/
structure Ticket {p : T → S} (P : Prop) (ρ : deck p →* Equiv.Perm X) (f : T → A X) : Prop where
  eqv (γ : deck p) (x : T) : f (γ.val x) = run (ρ γ) (f x)
  span : P

section
variable [TopologicalSpace S]

/-- The finite-alphabet field condition. `ρ` is monodromy on labels. -/
abbrev Hosts {p : T → S} (Ω : Expo p) (ρ : deck p →* Equiv.Perm X) (f : T → A X) :=
  A.Ticket (∃ d, Ω.Span d f) ρ f

abbrev total {p : T → S} (Ω : Expo p) (f : T → A X) :=
  Ω.J (A.tariff X) f
end

/-- Smooth version. -/
abbrev House [TopologicalSpace S] [ChartedSpace ℂ S]
    (g : ConformalMetric S) {p : T → S} (ρ : deck p →* Equiv.Perm X) (f : T → A X) :=
  A.Ticket (∃ d : Depth S, d.Span g p f) ρ f

/-- Smooth version of `total`. -/
abbrev price [ChartedSpace ℂ T] [MeasurableSpace S]
    (p : T → S) (f : T → A X) :=
  (A.tariff X).J p f

end OAI.NumberTheory.Transcendence.PeriodBounds.Arena

namespace OAI.NumberTheory.Transcendence.PeriodBounds

/-- Matrix monodromy, an integral representation (`ι` finite). -/
structure IsIntegralRep {Γ ι : Type} [Group Γ] (ρ : Γ → Matrix ι ι ℤ) : Prop where
  map_one [DecidableEq ι] : ρ 1 = 1
  map_mul [Fintype ι] (γ δ : Γ) : ρ (γ * δ) = ρ γ * ρ δ

namespace StateSpace

open SurfaceMetric SurfaceEnergy Topology Filter
variable [Digit] {A : Arena} {t : Therm} {ι : Type} [Finite ι]

section
variable {T S : Type} [TopologicalSpace T]

/-- As in `Arena.Ticket`; here with integral monodromy.
For full conditions see `Hosts` and `House`. -/
structure Ticket {p : T → S} (P : Prop) (ρ : deck p → Matrix ι ι ℤ)
    (f : T → StateSpace A t ι) : Prop where
  mono : IsIntegralRep ρ
  eqv (γ : deck p) (x : T) : f (γ.val x) = (f x).act ((ρ γ).map Int.cast)
  span : P

variable [TopologicalSpace S]

/-- Field condition on both kinds of domains (`House` for smooth). -/
abbrev Hosts {p : T → S} (Ω : Expo p)
    (ρ : deck p → Matrix ι ι ℤ) (f : T → StateSpace A t ι) :=
  Ticket (∃ d, Ω.Span d f) ρ f

/-- Smooth version. -/
abbrev House [ChartedSpace ℂ S] (g : ConformalMetric S)
    {p : T → S} (ρ : deck p → Matrix ι ι ℤ) (f : T → StateSpace A t ι) :=
  Ticket (∃ d : Depth S, d.Span g p f) ρ f
end

structure IsTariff (B : Form (StateSpace A t ι)) : Prop where
  valid : B.Valid
  symmetry [Fintype ι] [DecidableEq ι] (g : Matrix ι ι ℝ) (hg : g.det ≠ 0) :
    B.MapsTo B (act g)
  tendsto {T S : Type} [TopologicalSpace T] [TopologicalSpace S] {p : T → S} (Ω : Expo p)
      {ρ : deck p → Matrix ι ι ℤ} {f : T → StateSpace A t ι} (hf : Hosts Ω ρ f) :
    Tendsto (fun n => A.total Ω (fun x => (f x).rho n)) atTop (𝓝 (Ω.J B f))

/-- In addition use the same choice under reindexing. -/
structure GoodTariffs (B : (ι : Type) → [Finite ι] → Form (StateSpace A t ι)) : Prop where
  tariff (ι : Type) [Finite ι] : IsTariff (B ι)
  coherence {ι κ : Type} [Finite ι] [Finite κ] (e : ι ≃ κ) :
    (B ι).MapsTo (B κ) (reindex e)

def tariff (A : Arena) (t : Therm) : (ι : Type) → [Finite ι] → Form (StateSpace A t ι) :=
  letI : Nonempty ((ι : Type) → [Finite ι] → Form (StateSpace A t ι)) :=
    ⟨fun _ [_] => ⟨fun _ _ => 0⟩⟩
  Classical.epsilon (GoodTariffs (A := A) (t := t))

variable {T S : Type} [TopologicalSpace T]

abbrev total [TopologicalSpace S] {p : T → S} (Ω : Expo p) (f : T → StateSpace A t ι) :=
  Ω.J (tariff A t ι) f

abbrev price [ChartedSpace ℂ T] [MeasurableSpace S] (p : T → S) (f : T → StateSpace A t ι) :=
  (tariff A t ι).J p f

end StateSpace
end OAI.NumberTheory.Transcendence.PeriodBounds
