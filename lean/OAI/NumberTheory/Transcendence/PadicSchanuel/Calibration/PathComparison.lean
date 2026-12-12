module

public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.FrameCost
public import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.TransportTelescoping
public import OAI.NumberTheory.Transcendence.PadicSchanuel.TorusPaths.FrameCompatibility
import OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration.MarkingComparison

/-!
# Realizing a torus path by arithmetic transport

The local cost estimates and exact archimedean formulas combine along a
finite sequence of marked torus legs.
-/

@[expose] public noncomputable section
open OAI.NumberTheory.Transcendence.PadicSchanuel.LocalWeights

namespace OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
open OAI.NumberTheory.Transcendence.Schanuel ThermalPrice TorusPaths Filter
variable {p n L : ℕ} [Fact p.Prime] [StateSpace.Facts] [HasFullValueGroup]
variable {D : IntegralScale} {z : Fin n → ℂ_[p]} {t : ℂ_[p]} {tc : ℂ}
variable {P : Packet D.clock z t tc L} {B : Base P} {d : ℕ}
variable {A : Preset B} {s : MeasurementStage (P.job d)} {u : LocalPriceExtension p}

variable [Fact L.Prime]

namespace SimultaneousMarking

variable (l : SimultaneousMarking A s u) (r : PolylogEncodingShape P.h P.sel)
variable (v : PermutationRepresentation s L r.shape) (w : WidthProfile)

lemma port_eq_arc (c e α) {arc test : Bool} (h : arc ≤ test) (i b) :
    l.port r v w c e arc ((l.charge α).shot test i b) (s.f.n i) b =
    l.port r v w c e arc ((l.charge α).shot true i b) (s.f.n i) b := by
  cases test
  · obtain rfl : arc = false := by cases arc; rfl; exact absurd h (by decide)
    have hr : (l.mark (s.f.n i)).root false ((l.charge α).shot false i b) =
        (l.mark (s.f.n i)).root false ((l.charge α).shot true i b) := by
      funext q; cases q <;> rfl
    unfold port Marks.port Marks.stay
    rw [hr]
    rfl
  · rfl

variable {v w}

/-- The arithmetic step with prescribed arch ride. -/
def stroke (c : ℕ → PathStep (ThetaLimit n) → r.shape.Code) (g : TransportFamily v w) (α : (P.job d).P)
    (arc : Bool) (e : PathStep (ThetaLimit n)) : MetricComparison.PairedOperator s.f (v.productRack w) where
  arch i := l.ride r g arc i e
  loc i b := l.port r v w (fun m => c m e) e arc ((l.charge α).shot true i b) (s.f.n i) b

omit [HasFullValueGroup] [Fact L.Prime] in
lemma eval_turn_eq_mode (v : PermutationRepresentation s L r.shape) (w : WidthProfile) (i b g) :
    evalGL b (v.toEndomorphisms w i g) = OAI.LinearAlgebra.Matrix.permuteJets (w.width (s.f.n i) b) (v.act (s.f.n i) b g) := by
  rw [v.toEndomorphisms_eq_parallel]
  apply Units.ext
  rfl

lemma outing (cost : FrameCost) (ne : L ≠ p) (thin : w.ScaleBounded (P.job d))
    (c : ℕ → PathStep (ThetaLimit n) → r.shape.Code)
    (fuel : ∀ᶠ m in D.U, ∀ arc e, PathStep.Allowed arc e → Fueled r (c m e) e arc (D.clock.k m) D.clock.a)
    (g : TransportFamily v w) (match_geo : g.MatchesFrames ThetaLimit.v ThetaLimit.w c l.logs)
    (α : (P.job d).P) :
    Nonempty (PathTransport l r g α) := by
  have fuel' := s.f.tendsto.eventually fuel
  refine l.passage r g α (l.stroke r c g α) ?_ (fun _ _ _ => rfl) ?_
  · intro arc e he
    have hs (test) (hle : arc ≤ test) :
        ((l.charge α).scope test).ok (l.stroke r c g α arc e) := by
      refine cost ne l r v w thin α (fun m => c m e) e arc test hle
        (fuel.mono fun _ hi => hi _ _ he) _ ?_
      filter_upwards [fuel', l.arch_good, l.phase, l.arch_mark, match_geo arc e he] with i fi gi pi mi hi
      filter_upwards [gi, pi, mi, hi] with b gb pb mb hb
      refine ⟨?_, (l.port_eq_arc r v w (fun m => c m e) e α hle i b).symm⟩
      change evalGL b (l.ride r g arc i e) = _
      unfold ride label
      rewrite [map_mul, map_mul, map_inv, hb, eval_turn_eq_mode, eval_turn_eq_mode]
      exact ((gb arc).arch (w.width (s.f.n i) b) (v.act (s.f.n i) b)
        (r := r) (c := c (s.f.n i) e) (e := e) (fi arc e he) (fun _ => rfl)
        (l.logs arc i b) (l.χ i) (l.shade arc i) pb (mb arc)).symm
    cases arc
    · exact ⟨hs false le_rfl, hs true (by decide)⟩
    · exact hs true le_rfl
  · filter_upwards [fuel', l.loc_good α, l.loc_mark α] with i fi gi mi
    filter_upwards [gi, mi] with b gb mb
    intro e he
    unfold swift
    rewrite [eval_turn_eq_mode, eval_turn_eq_mode]
    exact Marks.Good.loc (w.width (s.f.n i) b) (v.act (s.f.n i) b)
      (r := r) (c := c (s.f.n i) e) (e := e)
      (fun arc => gb arc true)
      (fun arc => fi arc e (fun h => absurd h he)) (l.shift α i) mb

end SimultaneousMarking

end OAI.NumberTheory.Transcendence.PadicSchanuel.Calibration
