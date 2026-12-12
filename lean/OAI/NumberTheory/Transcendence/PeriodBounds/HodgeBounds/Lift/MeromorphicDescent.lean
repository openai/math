module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.Continuity
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceEnergy.JetCost.LinearDescent
public import OAI.NumberTheory.Transcendence.PeriodBounds.SurfaceMetric.UnramifiedCovers


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
open SurfaceMetric SurfaceEnergy JetCost Manifest TopologicalSpace Matrix Filter _root_.Topology

variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}

/-- Relation away from branch values. -/
def above (r : Roof p) (x y : r.cap.X) : Prop :=
  r.globe x = r.globe y ∧ r.globe x ∉ branchValues r.globe

def placemark (r : Roof p) (l : ℝ) (x u : r.T) := slip r x u / Real.exp l

structure Approved (r : Roof p) (x y : r.T) (l : ℝ) : Prop where
  finite : FiniteHol r.globe
  degree : fiberDegree r.globe = Nat.card (deck r.b)
  good (a : Ω) : (a.val : OnePoint ℂ) ∉ branchValues r.globe
  placements (a : r.T) : Tendsto (placemark r l a) (𝓝 a) (𝓝 0)
  issued (P : ℕ) :
    ∃ D : r.cap.X → ℕ, SurfaceEnergy.MeromorphicJets.Away (r.duo x y l) D ∧ (∀ t, D (r.cap.ι t) = 0) ∧
    ∀ᶠ z : r.T × r.T in 𝓝 (x, y),
      ∀ {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
        {ρ : deck r.b → Matrix U U ℂ} {F : r.T → Matrix U V ℂ} {G : r.T → Matrix V U ℂ},
        (∀ γ, ρ γ * (ρ γ)ᴴ = 1) → Rig r ρ P F G →
        ∀ d, ∃ E : Issued (above r) (r.duo x y l) D (placemark r l x z.1)
            (placemark r l y z.2) ρ ρ d,
          (∀ (t : r.T) (γ : deck r.b),
            E.system.change (r.cap.ι t) (r.cap.ι (γ.val t)) = ρ γ) ∧
          (∀ t v, E.f v (r.cap.ι t) = umbra r z.1 (Real.exp l) d F G t *ᵥ v) ∧
          ∀ m v b (k : Fin m),
            (passageJet r z.1 z.2 d m F G l *ᵥ v) (b,k) =
            PowerSeries.coeff k.val (taylorSeries 0 (E.h v b))

class Customs : Prop where
  -- Also record this scale formula for section alignment (already used in ShoreProof).
  scaled {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → Ω} {r : Roof p}
    {U V : Type} [Fintype U] [DecidableEq U] [Fintype V] [DecidableEq V]
    {P : ℕ} {F : r.T → Matrix U V ℂ}
    (h : Mast r P F) (x : r.T) (s a : ℂ) (d : ℕ) :
    jetMat d (ink r x (s*a) F) * onModes V (stretch d a) =
      onModes U (stretch d a) * jetMat d (ink r x s F)
  approve {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
    {p : S → Ω} {r : Roof p} {x y : r.T} {l : ℝ} (cof : (Ω : Set ℂ)ᶜ.Finite)
    (tw : Twins Ω (r.b x) (r.b y) l) : Approved r x y l

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
