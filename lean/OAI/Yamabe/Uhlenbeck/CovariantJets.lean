module
public import OAI.Yamabe.Rn.Coordinates
public import OAI.Yamabe.Manifolds.Bundle.Connection

namespace OAI

/-!
# Local gauge-covariant jets

Raw fields on the model four-space as in Manifolds; use on open subdomains.
These jets are taken using coordinate vector fields (flat connection on
the base), while gauge-covariant in the fibers.
-/

set_option autoImplicit false
set_option maxSynthPendingDepth 8

@[expose] public noncomputable section

namespace Yamabe.Uhlenbeck.RadialGauge
open Manifolds Set Filter Topology
open scoped Yamabe.NormedInstances

variable
  {G : Type} [Group G] [TopologicalSpace G] [Space G] [LieGroup G]
  {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Standing hypotheses for calculus on open subdomains of E4. -/
structure RegularConnection (P : Bundle E4 G) (A : Connection E4 G) (s : Set E4) : Prop where
  op : IsOpen s
  pb : P.RegularOn ⊤ s
  conn : P.SmoothConnectionOn ⊤ A s

/-- Smooth field in the associated vector bundle. -/
def SmoothSection (P : Bundle E4 G) (ρ : G →G (V ≃L[ℝ] V)) (v : E4 → V) (s : Set E4) : Prop :=
  (P.push ρ).SmoothSectionOn ⊤ v s

section
variable (P : Bundle E4 G) (A : Connection E4 G) (ρ : G →G (V ≃L[ℝ] V))

/-- Covariant derivative in direction a. -/
def covariantDeriv (a : E4) (v : E4 → V) (x : E4) : V :=
  (P.push ρ).covariantDerivative (Connection.push ρ A) v x a

/-- Coordinate derivative. -/
abbrev dv (i : Fin 4) : (E4 → V) → E4 → V :=
  covariantDeriv P A ρ (E4.basis i)

/-- Word of coordinate derivatives. -/
def covariantJet (w : List (Fin 4)) (v : E4 → V) : E4 → V :=
  w.foldr (dv P A ρ) v

@[simp] theorem covariantJet_nil (v : E4 → V) : covariantJet P A ρ [] v = v :=
  rfl

@[simp] theorem covariantJet_cons (i : Fin 4) (w : List (Fin 4)) (v : E4 → V) :
    covariantJet P A ρ (i :: w) v = dv P A ρ i (covariantJet P A ρ w v) :=
  rfl

theorem covariantJet_append (w z : List (Fin 4)) (v : E4 → V) :
    covariantJet P A ρ (w ++ z) v = covariantJet P A ρ w (covariantJet P A ρ z v) := by
  simp [covariantJet]

/-- Curvature components. -/
def curvatureComponents (i j : Fin 4) (x : E4) : Lie G :=
  P.curvature A x ![E4.basis i, E4.basis j]

end

variable {I : Type}

/-- Uniform bounds on all jets (including the field itself). -/
def BoundedCovariantJets (l : Filter I) (P : I → Bundle E4 G) (A : I → Connection E4 G)
    (ρ : G →G (V ≃L[ℝ] V)) (v : I → E4 → V) (s : Set E4) : Prop :=
  ∀ w, ∃ C : ℝ, ∀ᶠ i in l, ∀ x ∈ s, ‖covariantJet (P i) (A i) ρ w (v i) x‖ ≤ C

/-- Uniform bounds on all jets of curvature components. -/
def CurvatureBounds (l : Filter I) (P : I → Bundle E4 G) (A : I → Connection E4 G) (s : Set E4) :
    Prop :=
  ∀ j k, BoundedCovariantJets l P A (Lie.Ad G) (fun i => curvatureComponents (P i) (A i) j k) s

section
variable {l : Filter I} {P : I → Bundle E4 G} {A : I → Connection E4 G}
  {ρ : G →G (V ≃L[ℝ] V)} {v : I → E4 → V} {s t : Set E4}

theorem BoundedCovariantJets.mono (h : BoundedCovariantJets l P A ρ v s) (ht : t ⊆ s) :
    BoundedCovariantJets l P A ρ v t := by
  intro w
  obtain ⟨C, hC⟩ := h w
  exact ⟨C, hC.mono fun _ hi x hx => hi x (ht hx)⟩

theorem CurvatureBounds.mono (h : CurvatureBounds l P A s) (ht : t ⊆ s) :
    CurvatureBounds l P A t :=
  fun i j => (h i j).mono ht

end

end Yamabe.Uhlenbeck.RadialGauge

end

end OAI
