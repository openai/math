/-
This extends the cusp comparison argument for thermal activation in
*Arithmetic estimates* §F and *p-adic Schanuel* appendix.
-/
module

public import OAI.NumberTheory.Transcendence.PeriodBounds.CuspLimits.TemperatureLimit
public import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.RegisterUnits
import OAI.NumberTheory.Transcendence.PeriodBounds.ThetaGates.CircleInterpolation

/-!
# Center and bottom temperature limit, proof

Thin wrappers for CenterMap and CenterLim.
-/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Transcendence.PeriodBounds
open OAI.NumberTheory.Transcendence.Schanuel.Circuit OAI.NumberTheory.Transcendence.Schanuel.CAT
open Arena Filter
open scoped unitInterval NNReal Topology

open ThetaGates
open scoped Alphabet

universe u

section
variable [CenterLim.{0,1,u}] [CenterMap.{1,1}]
  [OriginalSpaceLaws] [Digit] (F : ThermalInput) [F.Policy]
  {D : Type u} {c : Circle → D}

private lemma lim_center (h : Partition c) {A : F.sea.Reg}
    {x : D → (∀ j, Dome F.C F.Bin (A.obj j).val)}
    {p : D → F.sea.Lake A} (hp : ∀ d, F.sea.Lim (x d) (p d)) :
    F.sea.Lim (fun j => ThetaGates.center (fun ζ => x (c ζ) j)) (ThetaGates.center (fun ζ => p (c ζ))) := by
  have : Fact (0 < F.ratio) := ⟨F.ratio_pos⟩
  let b j d : F.sea.Stage j A := ⟨x d j⟩
  unfold WireLimit.Lim
  refine (CenterLim.lim h (b := b) (a := p) hp).congr (.of_forall fun j => ?_)
  exact (CenterMap.map SurfaceEnergy.Zoom.wMap_mk (simple_post h.finite h.meas (x · j))).symm

private lemma paint_center (h : Partition c) {A : Reel F.sea.Reg} {m : ℕ}
    {x : D → (∀ j, Dome F.C F.Bin ((A.obj m).obj j).val)}
    {p : D → F.room A} (hp : ∀ d, F.Paint m (x d) (p d)) :
    F.Paint m (fun j => ThetaGates.center (fun ζ => x (c ζ) j)) (ThetaGates.center (fun ζ => p (c ζ))) := by
  simp only [ThermalInput.Paint, WireLimit.RepresentsStage] at hp
  choose a v hv he using hp
  have a' := a (c 1)
  refine ⟨a', _, lim_center F h hv, ?_⟩
  exact (CenterMap.map (Reel.wMap_put a') (simple_post h.finite h.meas v)).trans
    (congrArg ThetaGates.center (funext fun ζ => he (c ζ)))

end

theorem TemperatureLimits.of_prerequisites [CenterLim.{0,1,u}] [CenterMap.{1,1}] [OldUnits] : TemperatureLimits.{u} where
  basin := by
   intro _ _ F _ _ D c h
   exact
    { lim := fun hp => lim_center F h hp
      paint := fun hp => paint_center F h hp
      read := by
       intro n X Y _ f l t ht
       let a d := F.A.shift (F.A.read (f d) (t-l)) l
       have e : F.R.embed (ThetaGates.center (fun ζ => a (c ζ))) =
           ThetaGates.center (fun ζ => F.R.embed (a (c ζ))) :=
         CenterMap.map F.R.wMap_embed (simple_post h.finite h.meas a)
       rw [e]
       exact paint_center F h (fun d => OldUnits.paint F F.R.toRecord n (f d) ht) }
  simple h b := simple_post h.finite h.meas b

end OAI.NumberTheory.Transcendence.PeriodBounds
