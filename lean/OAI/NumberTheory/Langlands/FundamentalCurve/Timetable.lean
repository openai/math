module

public import OAI.NumberTheory.Langlands.PNT.Primes
public import OAI.NumberTheory.Langlands.FundamentalCurve.Carriage.RideAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.TowerAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.EvalProfileAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Witness
import OAI.NumberTheory.Langlands.FundamentalCurve.Tower.ProjBasic
import OAI.NumberTheory.Langlands.FundamentalCurve.WireClass.Restricted
import OAI.NumberTheory.Langlands.ArithmeticIntersections.TapeTrivial

/-! Assemble the Timetable. -/

namespace OAI.NumberTheory.Langlands.FundamentalCurve

open ArithmeticIntersections Arith Tower Level TimeGroup

variable [HaveRails] {B : Base} [B.R.NeutralTensor] [B.Valid]
    {T : Tower B} [T.Valid]

section Scalar

variable [PNT.PrimeTheorem] [LevelCoverAPI] [TowerCompletionAPI]

theorem scalarRide {W : WireClass B.R} {U} {D : Carriage T W U} (r : D.Ready) :
    Rides T W B.D.sub ⊤ := by
  obtain ⟨t,v,h,hW⟩ := r.paid.tape
  have p := v.trivial_phase Unit
  have hm := p.isLevel h
  obtain ⟨f,hf⟩ := T.exists_proj hm
  obtain ⟨E,e,r⟩ := (HaveRails.routes hm hf).lie ⟨_,_,h,p,hW⟩
  have eq : E.H = ⊤ := e.trans (top_unique (fun _ _ => Subsingleton.elim _ _))
  have g := r.fixed
  rw [eq] at g
  rw [← (full (T := T)).fix_fiber]
  change Rides _ _ (T.D.fiber.fix (⊤ : Subgroup T.K)) _
  rw [g]
  exact ⟨E,eq,r⟩

end Scalar

section Lift

variable [ResolutionAPI false] [BasedLiftAPI false] [TowerCompletionAPI]
    [LevelCoverAPI] [TransitionAPI]
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsCompactLie G]
    {m : PrimeMotion B.P G} {f : T.Z →ₜ* TimeGroup G}

theorem liftSchedule (hm : m.IsLevel) (hf : T.Proj m f) : LiftSchedule m f := by
  have d := hf.quotient hm
  constructor
  · exact HaveRails.routes hm hf
  · intro X p hp z
    exact (d.eval z hp).symm
  · intro W z X p
    have v := W.valid_horiz m.D.sub
    exact (W.translate_realize v hm.cover.scales _ p).trans
      (d.eval z (W.mem_realize v p)).symm
  · intro fg W J D h z
    have le : D.sub ≤ m.D.sub := by rw [h.sys]; exact m.D.fiber.fix_le _
    have s : D.ScalesDegree := by
      intro t X p hp
      rw [h.action t p hp]
      exact hm.cover.scales _ (le hp)
    have time : f (z.1,1) = (z.1,1) := by
      have c : Continuous (fun t => (f (t,1)).2) := by fun_prop
      have : PreconnectedSpace (Multiplicative ℝ) := inferInstanceAs (PreconnectedSpace ℝ)
      let u := (isPreconnected_range c).subsingleton
      have g := congrArg Prod.snd (map_one f)
      exact Prod.ext (hf.timePreserving.fst _)
        (u ⟨_,rfl⟩ ⟨1, g⟩)
    intro X p
    have v := W.valid_horiz D.sub
    have a := W.mem_realize v p
    refine (W.translate_realize v s z p).trans ((h.action z _ a).trans ?_)
    rw [← time]
    exact (d.eval _ (le a)).symm

end Lift

variable [HaveSpectrum] [TraceKit B.R] [ResolutionAPI false]
    [BasedLiftAPI false] [BasedUniqueAPI]

variable {W W' : WireClass B.R} {U U'} {D : Carriage T W U} {D' : Carriage T W' U'}

theorem connections (r : D.Ready) (r' : D'.Ready) (hW : W.Within W') (h : U ≤ U') :
    D.Connections D' hW h := by
  constructor
  · exact hW.inclusion h
  · intro i hi x
    obtain ⟨y,rfl⟩ := (full (T := T)).structured.lift (T.D.sub.horiz false).realize.toMap x
    erw [D.commute,D'.commute]
    ext X
    exact y.iso (hi.commutes.some.c.app X)
  · rintro i hi x v ⟨e,rfl⟩ X s
    have eq : (W'.entry U' v e).restrict i.toMap = W.entry U v e := by
      ext Y
      exact e.point.iso (hi.commutes.some.c.app Y)
    rw [eq, (HaveRails.ticket r').evaluate, (HaveRails.ticket r).evaluate]
    exact e.trace_iso (hi.commutes.some.c.app X) _

variable (T)

public theorem assembleTimetable [LevelCoverAPI] [TowerCompletionAPI] [TransitionAPI]
    [HaveCompact] [HaveEscape] [PNT.PrimeTheorem] : Timetable T where
  schedule r := (HaveRails.ticket r).schedule (scalarRide r)
  connect := connections
  lift := liftSchedule

end OAI.NumberTheory.Langlands.FundamentalCurve
