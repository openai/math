module

public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Projector.Admits.Projection
public import OAI.NumberTheory.Langlands.LatticeModifications.SceneBeam

/-!
# Screens on seed inventories

Specify an arrow along a projector using `Emits`. The important data:
what happens to the (restricted) seeds, and respect of pricing.
In particular the chosen arrow itself doesn't depend on which probes,
markers, witnesses etc. were used to verify the specialization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Emission
open _root_.CategoryTheory Filter DG PIT
open scoped Ac

variable {K : Ac.{0}} [Tensor K] {I J : Type}
variable {D : Type} [AddCommGroup D]

variable {x : Lot K I} {eff : D → Prop} {ι : Type} {L : Lab ι}

/-- Scene on a seed inventory. -/
structure Screen (x : Lot K I) (eff : D → Prop) (L : Lab ι) where
  house : L.Venue
  eval : (x.seeds eff).Rep house.C.Obj

namespace Screen
variable (A : Screen x eff L) (m : Seal.Mode)

@[instance_reducible] def scene : Scene L where
  house := A.house
  seed := x.seeds eff
  eval := A.eval

abbrev sec := A.scene.sec m

abbrev gen : (x.seeds eff).Rep (A.sec m).C.Obj := A.scene.gen m

abbrev key := (A.gen m).pre (x.take eff)

open Probe

variable {σ : Type} [Fintype σ] {d : σ → ℕ} {H : Heart}

/-- Beam test with a scale; requested for any Mint on H.
For example, if a marker of a different weight is being used for this
comparison, then the evaluated roll may have values scaled relative to the
screen's normal marker.
-/
def Paints (s : Lab.Stencil σ ι) (R : Roll (x.seeds eff) (Line ℚ d) H.C) (r : ℝ) :
    Prop :=
  (∀ i, ∀ᶠ t in probeHigh d, R.live i t) ∧
  ∀ (X : Mint H) (a : ℝ), X.Good a →
    ProbeBeam L s (R.post X.up) (A.sec m).P.price (A.gen m) (r * a)

end Screen

namespace Projector

variable [Serre.Available.{0}] {y : Lot K J} {b : x.U.Branch y.U}
variable (P : Projector x y b) (m : Seal.Mode)
variable (A : Screen x eff L) (B : Screen y eff L)

/-- Characterizing the induced arrow on sections. -/
structure Emits (r : ℝ) (F : (A.sec m).C ⟶ (B.sec m).C) : Prop where
  shows : A.scene.Runs m (B.sec m).P.price r F
  admits : P.Admits
  carries : Nonempty ((admits.signal eff).Carry ((A.key m).post F.h) (B.key m))

/-- The induced arrow. Total (fallback for inadmissible specialization). -/
def emit : (A.sec m).C ⟶ (B.sec m).C :=
  Classical.epsilon fun F => ∃ r, P.Emits m A B r F

end Projector
end OAI.NumberTheory.Langlands.LatticeModifications.Emission
