module

public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.LoopConstruction
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.RankEstimate
public import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustness
public import OAI.NumberTheory.Transcendence.PeriodBounds.ResidueLength.Registry
import OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.AnnularComparison.ConeRobustnessProof
import OAI.NumberTheory.Transcendence.PeriodBounds.MetricCompletion.SpacePurity

/-!
# Calibration of short sprints

*Arithmetic estimates* H. Outside TR.
-/

@[expose] public section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration

open Filter AnnularComparison SurfaceMetric Arena OAI.NumberTheory.Transcendence.Schanuel.Circuit

theorem shortCalibration_holds [GlobalRecentering] [Primed] [Guarded]
    [Facts] [Expo.FinitePricing] [ArenaPricing] [CoverDepthLaw] [Hoist] [Hull]
    (read : Jet.Anchorage) (exist : Jet.Harbors) (sq : Jet.SquareFrame)
    (short : Jet.EdgeShort) (err : Jet.LoopError) (negativeDrift : NegativeDrift)
    (bal : BalanceClaim) : ThermalCalibrationLaw := by
  intro _ _ t L R D d pos
  obtain ⟨D',ge,kick⟩ := ((eventually_ge_atTop D).and (kicks read exist sq short)).exists
  obtain ⟨rate,lim,latch⟩ := bal t L D' (max R 0)
  obtain ⟨δ,hd,e⟩ := latch d pos
  have pos' := mul_pos hd hd
  refine ⟨δ*δ,pos',?_⟩
  filter_upwards [eventually_gt_atTop 1, lim.eventually (ge_mem_nhds pos'), e]
    with k hk ok eq A thermal
  obtain ⟨F,_,_,_,rfl,rfl⟩ := thermal
  intro X _ _ wx hot π x cx shortStepChain
  have wx' := wx.trans (mul_le_mul_of_nonneg_right (le_max_left R 0) (Real.log_pos hk).le)
  obtain ⟨loops, lanes, fast⟩ := fastLoops negativeDrift err kick hk hd
    (BoundedStepChain.weaken shortStepChain hk.le ge le_rfl)
  let r := F.ink
  refine ⟨r.G,F,F.Bin,r.season,rfl,Fact.out,r.jointEstimate,?_⟩
  have rigid z (cz : Caps t.l t.u z)
      (lz : ∀ rev, Trail (Lane F δ t D' (δ*δ)) L z z (loops rev)) :
      Rigid r d δ (hum loops) (debut r.G t 0 z) := by
    have h := eq F rfl δ hd le_rfl ok wx' wx' 0 le_rfl (le_max_right ..)
      z cz loops lz 1 (hum loops) (fun _ => .of_forall fun _ => rfl) r
    rwa [show lead (X := X) (Y := X) 1 = (idG : (X × X) ⇝ (X × X)) from rfl, run_id] at h
  have anch := rigid _ (caps_extreme hot) fun rev =>
    (lanes rev).mapVertices (fun _ => F.A.anchor (X × X) (extreme t hot))
      (fun _ _ _ h => h.anchor hot)
  rw [debut_extreme] at anch
  filter_upwards [rigid x cx lanes,anch] with c xx base
  obtain ⟨p,paint,acc⟩ := fast c.n
  obtain ⟨u,matchG⟩ := Guarded.hatch acc
  rw [← funext matchG] at acc
  have move : dist (hallO F.C _) (run u (hallO F.C _)) ≤ δ * uMac F.k c.n := by
    rw [acc.unchanged.fixes, dist_self]
    exact (mul_pos hd (uMac_pos hk c.n)).le
  exact ⟨_,p,paint,u,acc,xx u (.of_forall matchG) move,base u (.of_forall matchG) move⟩

end OAI.NumberTheory.Transcendence.PeriodBounds.HodgeBounds.ShearCalibration
