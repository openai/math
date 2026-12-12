module

public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.DeckModels
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.BoundaryEnergy

/-!
# Cost of finite-monodromy fields

On a connected finite-type surface `S`, with fields presented via a regular
cover (e.g. the universal cover). We allow punctures; we may in particular
delete orbifold points and work with fields presented upstairs on a
trivializing finite cover, compactified, and there Hölder.

`Cargo` below (*Arithmetic estimates* §C.7 "Fields of finite monodromy") includes:

* existence of a trivializer (`GeometricSystem`);
* given Hölder extension along **some** trivializer (or just local
  charts), Hölder extension along **any** and independence of
  normalized field cost;
* include in particular any `Roof` killing monodromy.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric

open SurfaceEnergy OAI.NumberTheory.Transcendence.Schanuel CAT Set Filter
open scoped Topology ENNReal

universe u

section

variable {S U : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
  [TopologicalSpace U] [ChartedSpace ℂ U]
  {p : U → S} {X : Type u} [MetricSpace X] [WSpace X]

/-- Compactified finite trivializing cover. Branching and disconnected
`T` allowed. Include any choice of trivialization `frame`, locally constant
on the fiber product, compatible with the deck presentation. -/
structure GeometricSystem (ρ : deck p →* (X ≃ᵢ X)) where
  T : Type
  [top : TopologicalSpace T]
  [charts : ChartedSpace ℂ T]
  [surf : IsSurface T]
  [nonempty : Nonempty T]
  b : T → S
  finite : FiniteHol b
  cap : Cap T
  frame : T → U → X ≃ᵢ X
  const : ∀ t x, b t = p x → ∀ᶠ z in 𝓝 (t,x),
    b z.1 = p z.2 → frame z.1 z.2 = frame t x
  compat : ∀ (γ : deck p) t x, b t = p x → frame t (γ.val x) * ρ γ = frame t x
  w : ∀ t x, b t = p x → WMap (frame t x)

attribute [instance] GeometricSystem.top GeometricSystem.charts GeometricSystem.surf GeometricSystem.nonempty

variable {ρ : deck p →* (X ≃ᵢ X)}

structure GeometricSystem.Carries (v : GeometricSystem ρ) (f : U → X) (F : v.cap.X → X) : Prop where
  eq : ∀ t x, v.b t = p x → F (v.cap.ι t) = v.frame t x (f x)
  hold : Hold F

open scoped NNReal

/-- The condition on a field: Hölder in some local branched charts upstairs.
Around the marked point `s`, `d` parametrizes (possibly with branching).
A frame is a locally constant choice of isometric trivialization in that chart,
on the part over the interior surface. -/
structure LocalTrivialization (ρ : deck p →* (X ≃ᵢ X)) (f : U → X) (c : Cap S) (s : c.X) where
  d : ℂ → c.X
  hol : HolAt d 0
  zero : d 0 = s
  nc : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), d z = s
  V : Set ℂ
  nhds : V ∈ 𝓝 0
  frame : ℂ → U → X ≃ᵢ X
  const : ∀ z ∈ V, ∀ x, d z = c.ι (p x) → ∀ᶠ t in 𝓝 (z,x),
    d t.1 = c.ι (p t.2) → frame t.1 t.2 = frame z x
  compat : ∀ (γ : deck p), ∀ z ∈ V, ∀ x, d z = c.ι (p x) →
    frame z (γ.val x) * ρ γ = frame z x
  field : ℂ → X
  value : ∀ z ∈ V, ∀ x, d z = c.ι (p x) → field z = frame z x (f x)
  hold : ∃ A t : ℝ≥0, 0 < t ∧ HolderOnWith A t field V

variable [Space X]

def GeometricSystem.toll (v : GeometricSystem ρ) (F : v.cap.X → X) : ℝ≥0∞ :=
  cost F / fiberDegree v.b

structure TrivializationCostLaw (ρ : deck p →* (X ≃ᵢ X)) : Prop where
  trivializer : Nonempty (GeometricSystem ρ)
  compact [CompactSpace S] {f : U → X} :
    Equivariant ρ f → Hold f → ∀ v : GeometricSystem ρ, ∃ F, v.Carries f F
  overlook {f : U → X} (c : Cap S) :
    Equivariant ρ f → (∀ s, Nonempty (LocalTrivialization ρ f c s)) →
    ∀ v : GeometricSystem ρ, ∃ F, v.Carries f F
  transfer {f : U → X} {v : GeometricSystem ρ} {F : v.cap.X → X} :
    Equivariant ρ f → v.Carries f F → ∀ w : GeometricSystem ρ, ∃ G, w.Carries f G
  independent {f : U → X} {v w : GeometricSystem ρ} {F : v.cap.X → X} {G : w.cap.X → X} :
    Equivariant ρ f → v.Carries f F → w.Carries f G → v.toll F = w.toll G
  roof {f : U → X} {v : GeometricSystem ρ} {F : v.cap.X → X} :
    Equivariant ρ f → v.Carries f F → ∀ r : Roof p, r.ψ.ker ≤ ρ.ker →
    ∃ G : r.cap.X → X, Hold G ∧ (∀ x, G (r.cap.ι (r.q x)) = f x) ∧
      cost G / Nat.card (deck r.b) = v.toll F
  of_roof {f : U → X} (r : Roof p) {G : r.cap.X → X} :
    Equivariant ρ f → r.ψ.ker ≤ ρ.ker → Hold G →
    (∀ x, G (r.cap.ι (r.q x)) = f x) →
    ∃ (v : GeometricSystem ρ), ∃ F, v.Carries f F ∧ v.toll F = cost G / Nat.card (deck r.b)

end

class Cargo : Prop where
  law {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] [IsSurface S]
      {U : Type} [TopologicalSpace U] [ChartedSpace ℂ U] [IsSurface U] {p : U → S}
      {X : Type u} [MetricSpace X] [Space X] [WSpace X] [CompleteSpace X]
      [DiskSpace X] [PureSpace X]
      {ρ : deck p →* (X ≃ᵢ X)} :
    Reg p → Hol p → Nonempty (Cap S) →
    (∀ γ, WMap (ρ γ)) → (range (ρ : deck p → X ≃ᵢ X)).Finite → TrivializationCostLaw ρ

end OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric
