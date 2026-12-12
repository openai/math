module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift.GeometricPeriods

/-!
# Fixed-passage geometry (both papers)

See `Leadline` for the pointwise norm and change-of-modes result.
For the actual principal-part and pole statement see separately.

TR.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift

open SurfaceMetric TopologicalSpace
open scoped Matrix.Norms.L2Operator

/-- Source scale, target scale, and final translation. -/
structure Helm where
  s : ℂ
  t : ℂ
  z : ℂ

/-- *Arithmetic estimates* marking for an edge with displacement δ. -/
def direction (normed : Bool) (δ : ℂ) : Helm :=
  if normed then ⟨δ, δ, -1⟩ else ⟨1, 1, -δ⟩

def Shallow (L : ℝ) (w : ℂ) : Prop :=
  Real.exp (-L) ≤ ‖w‖ ∧ ‖w‖ ≤ Real.exp L

structure Helm.Safe (h : Helm) (L : ℝ) : Prop where
  left : Shallow L h.s
  right : Shallow L h.t
  bound : ‖h.z‖ ≤ Real.exp L

/-- Room and scale bounds with depth L. -/
structure Seaway (Ω : Opens ℂ) (a b : ℂ) (L : ℝ) : Prop where
  one : 1 ≤ L
  left : ‖a‖ ≤ Real.exp L
  right : ‖b‖ ≤ Real.exp L
  ball_left : Metric.ball a (Real.exp (-L)) ⊆ (Ω : Set ℂ)
  ball_right : Metric.ball b (Real.exp (-L)) ⊆ (Ω : Set ℂ)
  span : Shallow L (b - a)

section
variable {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S] {p : S → Ω}
  {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]

variable (r : Roof p) (x y : r.T) (L H : ℝ) (d m : ℕ)
  (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ)

def passageJet (l : ℝ) :=
  tunnel r x (Real.exp l) d y (Real.exp l) m F G

def piloted (h : Helm) :=
  onModes U (translateMat d m h.z) * tack r x h.s d y h.t m F G

/-- Local frame bounds; small neighborhood compared with allowed room. -/
def Ballast : Prop :=
  (∀ z : ℂ, ‖z‖ ≤ Real.exp (-(L+1)) → ‖G (window r.b x z)‖ ≤ Real.exp H) ∧
  (∀ z : ℂ, ‖z‖ ≤ Real.exp (-(L+1)) → ‖F (window r.b y z)‖ ≤ Real.exp H)

structure Ballasted (l : ℝ) (h : Helm) : Prop where
  passage : ‖passageJet r x y d m F G l‖ ≤ Real.exp (2*H + 1024*L*m)
  gate : ‖piloted r x y d m F G h‖ ≤ Real.exp (2*H + 4096*L*m)
  positive : ‖tack r x h.s d y h.t m F G‖ ≤ Real.exp (2*H + 4096*L*m)
  negative : ‖tunnel r x h.s d y h.t m F G‖ ≤ Real.exp (2*H + 1024*L*m)
  change :
    ∃ (A : Matrix (Fin d) (Fin d) ℂ) (B : Matrix (Fin d) (Fin m) ℂ),
      ‖A‖ ≤ Real.exp (1024*L*m) ∧ ‖B‖ ≤ Real.exp (1024*L*m) ∧
      piloted r x y d m F G h =
        onModes U B * passageJet r x y d m F G l * onModes U A

structure Waterline (r : Roof p) : Prop where
  pilot {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      {x y : r.T} {d m : ℕ}
      (F : r.T → Matrix U V ℂ) (G : r.T → Matrix V U ℂ)
      (n : Bool) (ne : slip r x y ≠ 0) :
    step r d m n x y F G = piloted r x y d m F G (direction n (slip r x y))
  estimate {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
      {x y : r.T} {L H l : ℝ} {d m : ℕ} {h : Helm}
      {F : r.T → Matrix U V ℂ} {G : r.T → Matrix V U ℂ}
      {ρ P} (rig : Rig r ρ P F G)
      (edge : Seaway Ω (r.b x) (r.b y) L)
      (safe : h.Safe L) (scale : |l| ≤ L)
      (bd : Ballast r x y L H F G) (pos : 0 < d) (long : d ≤ m) :
    Ballasted r x y L H d m F G l h
  ballast (b : Badge r) (L : ℝ) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {x y : r.T}, Seaway Ω (r.b x) (r.b y) L →
      ∀ {U V : Type} [Fintype U] [Fintype V] [DecidableEq U] [DecidableEq V]
        {ρ} {F : r.T → Matrix U V ℂ} {G : r.T → Matrix V U ℂ},
      b.Covers ρ F G → Ballast r x y L H F G

end

open Filter Topology

class Leadline : Prop where
  water {Ω : Opens ℂ} {S : Type} [TopologicalSpace S] [ChartedSpace ℂ S]
      {p : S → Ω} (r : Roof p) : Waterline r
  safe (n : Bool) {L : ℝ} {δ : ℂ} (hL : 1 ≤ L) (h : Shallow L δ) :
    δ ≠ 0 ∧ (direction n δ).Safe L
  edge {Ω : Opens ℂ} {a b : ℂ} {C k L : ℝ}
      (h : Edges Ω a b C k) (hk : 1 ≤ k) (hL : (1+C)*k ≤ L) :
    Seaway Ω a b L
  stable {Ω : Opens ℂ} {a b : ℂ} {L L' : ℝ}
      (h : Seaway Ω a b L) (larger : L < L') :
    ∀ᶠ z : ℂ × ℂ in 𝓝 (a,b), Seaway Ω z.1 z.2 L'

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.Lift
