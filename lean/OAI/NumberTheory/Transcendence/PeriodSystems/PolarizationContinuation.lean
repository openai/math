module

public import OAI.NumberTheory.Transcendence.PeriodSystems.AdmissibleVariations
public import OAI.NumberTheory.Transcendence.Geo.Analytic.DiskPropagation
public import OAI.NumberTheory.Transcendence.PeriodSystems.AnalyticBase
import OAI.NumberTheory.Transcendence.MumfordTate.H.HorizontalGraded
import OAI.NumberTheory.Transcendence.MumfordTate.H.VHSChart
import OAI.NumberTheory.Transcendence.PeriodRelations.Adelic.Polarization.Positivity
import OAI.NumberTheory.Transcendence.Groups.Hodge.Action
import OAI.NumberTheory.Transcendence.Exponential.Siegel.MatrixAnalytic

/-!
# Continuation of graded polarizations

Horizontal Hodge filtrations with constant intersection dimensions give
local analytic sections. The resulting real-analytic Hodge action lets
a fixed polarizing subspace propagate along holomorphic disks.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodSystems

open Groups Filter Module MumfordTate.H.VHS MatrixAnalytic
open OAI.NumberTheory.Transcendence.Analytic OAI.NumberTheory.Transcendence.Geo.Analytic
open PeriodRelations.Adelic.Polarization
open scoped _root_.Topology Matrix.Norms.Elementwise

variable {W : MarkedBase} {n : Type} [DecidableEq n] [Fintype n] {m : W.Cover → MHS n}

attribute [local instance] MarkedBase.plots

/-- A horizontal family with constant weight filtration and intersection dimensions. -/
structure IsHorizontalWithConstantRanks (m : W.Cover → MHS n) : Prop where
  weight (s t) : (m s).W = (m t).W
  rank (i p : ℤ) (s t : W.Cover) :
    finrank ℂ ↥((m s).W i ⊓ (m s).F p) =
      finrank ℂ ↥((m t).W i ⊓ (m t).F p)
  interior : IsGriffithsHorizontal m

private theorem horizontal_along_disk {f : ℂ → W.Cover} {z : ℂ} (h : IsGriffithsHorizontal m) (a : HolAt f z) :
    Horizontal (fun w => (m (f w)).F) z := by
  let i (z : ℂ) : Fin 1 → ℂ := fun _ => z
  have ap : HolAt (fun y : Fin 1 → ℂ => f (y 0)) (i z) :=
    a.comp (holAt_of_analyticAt (analyticAt_id.pi_apply _))
  exact (h 1 _ _ (ap.eventually.mono fun _ aw => aw.continuousAt)
    ((W.holIsoAt_coveringPoint _).holAt.comp ap)).comp (φ := i) (AnalyticAt.pi fun _ => analyticAt_id)

private theorem analytic_sections_inf_hodge (h : IsHorizontalWithConstantRanks m) {f : ℂ → W.Cover} {z : ℂ} (a : HolAt f z) (w p : ℤ) :
    Beams z (fun t => (m (f t)).W w ⊓ (m (f t)).F p) := by
  let A := (m (f z)).W w
  have eq (t r) :
      (((m (f t)).F r ⊓ A).map LinearMap.id) =
        (m (f t)).W w ⊓ (m (f t)).F r := by
    rw [Submodule.map_id, h.weight (f t) (f z), inf_comm]
  have hor : Horizontal (fun t r => (m (f t)).W w ⊓ (m (f t)).F r) z := by
    simp_rw [← eq]
    refine (horizontal_along_disk h.interior a).graded (U := ⊥) (m (f z)).opposed.antiF
      ?_ (fun p => .of_forall fun _ => by rw [inf_bot_eq, inf_bot_eq]) _ (by simp)
    intro r
    exact .of_forall fun t => by
      rw [inf_comm _ A, inf_comm _ A]
      convert h.rank w r (f t) (f z) using 1
      rw [h.weight (f t) (f z)]
  intro v hv
  obtain ⟨s, l, e, _⟩ := hor.lift p v hv
  exact ⟨s, e, l.hol.restrictScalars, l.mem⟩

/-- The subspace represents a polarization of the indicated weight-graded piece. -/
@[expose] def IsPolarizingAt (m : W.Cover → MHS n) (w : ℤ) (L : Lag n) (t : W.Cover) :=
  Paint w ((m t).W (w - 1)) ((m t).W w) (m t).action L

/-- Polarization by a fixed subspace propagates along holomorphic disks. -/
theorem propagates_polarizingSubspace (h : IsHorizontalWithConstantRanks m) (w : ℤ) (L : Lag n) :
    PropagatesAlongHolomorphicDisks (IsPolarizingAt m w L) := by
  intro D o c f a V big s hs z hz
  let M := m ∘ f
  have an (u : HT) : AnalyticOnNhd ℝ (fun t => ((M t).action u).val) D := by
    intro y hy
    have g (r p) : Beams y (fun t => (M t).W r ⊓ (M t).F p) := analytic_sections_inf_hodge h (a hy) r p
    have b (r p) : Beams y (fun t => (M t).W r ⊓ conjSub ((M t).F p)) := by
      simpa only [InfHomClass.map_inf, MHS.conjSub_W] using (g r p).conj
    refine Beams.action (L := fun i t => (M t).piece i) ?_ (M y).iSup_piece _
      (fun _ => ⟨_, Eventually.of_forall fun t _ l => (M t).action_mulVec u l⟩)
    rintro ⟨p, q⟩
    have tail : Beams y (fun t =>
        deligneTail (M t).W (fun r => conjSub ((M t).F r)) (p + q) p) :=
      Beams.iSup fun _ => Beams.iSup fun _ => b _ _
    refine (g (p + q) p).transverse_in ((b (p + q) q).sup tail) ((M y).W (p + q)) (.of_forall fun t => ?_)
    rw [sup_comm (_ ⊓ conjSub _), ← sup_assoc, (M t).opposed.sup_tail,
      sup_eq_left.mpr inf_le_left]
    exact congrFun (h.weight _ _) _
  exact paint_extend o c an big s
    (fun t ht => by
      rw [h.weight (f z) (f t)]
      exact hs t ht) z hz

end OAI.NumberTheory.Transcendence.PeriodSystems
