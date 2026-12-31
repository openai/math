module

public import OAI.NumberTheory.Langlands.LatticeModifications.Torque
public import OAI.NumberTheory.Langlands.LatticeModifications.Atrium.Strong
public import OAI.NumberTheory.Langlands.LatticeModifications.Physical
public import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw
import OAI.NumberTheory.Langlands.LatticeModifications.GentleClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ShellProof.ShellClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TrajClosure
import OAI.NumberTheory.Langlands.LatticeModifications.TailInvariant
import OAI.NumberTheory.Langlands.LatticeModifications.Force
import OAI.NumberTheory.Langlands.LatticeModifications.Fleet.SweepLaw.CyclonesClosure
import OAI.NumberTheory.Langlands.LatticeModifications.Closure.WhirlingClosure
import OAI.NumberTheory.Langlands.LatticeModifications.ClockData.Topology

/-!
# Torque in the physical atrium
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open ArithmeticIntersections Arith Filter

variable [HaveSun] [GenericKit.{0}] [Wires.ExtensionKit.{0, 0}] [VelocityKit.{0}]
  {F : Type} [Field F] [NumberField F] {S : FieldSetup F}

theorem Atrium.good.torque {W : Atrium S} [W.Physical] {o : Outpost W.bg} {l : S.Scope o.p}
    (h : W.good o l) (sw : (W.fleet o.p).SweepLaw.{0}) :
    o.Torque l := by
  have := haveTrajectory
  have := haveLocale
  have := gentleAPI
  have := ShellProof.shellAPI
  have esc : l.Whirling := by intro _; exact Closure.whirling h.1 l
  suffices o.Tropic l by
    intro _ _ _
    exact Outpost.Tropic.torque (by intro _ _ _; exact this) S.okLie (by intro _; exact esc)
  have has : (W.fleet o.p).has o.vox := by
    cases h.2 with
    | mk p e => exact (W.member p e).has
  intro I U y r A v
  refine ⟨sw.cyclones l U (C := fun _ => o.C) _ (fun _ => has) r A v _,
    GentleAPI.gentle (W.rigorous _) has _ v, ?_⟩
  have hs : ∀ᶠ i in U.f, (r.s i).Strict o.p (fun z => (y z).order) A := by
    refine (eventually_all_finset _).mpr fun b hb => ?_
    obtain ⟨vs,vp⟩ := v.strict b hb
    filter_upwards [v.s.side b hb,
      (v.s.color b hb).eventually (vs.eventually.and vp.eventually)] with i e hi
    rwa [e]
  exact hs.mono fun i hi => r.cut_remark ((W.rigorous _).consistent has).choir _ _ _ hi

end OAI.NumberTheory.Langlands.LatticeModifications
