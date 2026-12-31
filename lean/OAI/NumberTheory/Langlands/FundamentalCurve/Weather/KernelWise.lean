module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Weather.Knell
public import OAI.NumberTheory.Langlands.KernelDetermination
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.SampleAction

/-! # Kernel membership and determination -/

public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Weather

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G] [BorelSpace G]
    [IsTopologicalGroup G] [CompactSpace G] {l : t.Label G} {s : Sample P G}
    (h : Weather l s)

include h

theorem kernel_mem (a : Profile G) {w} (hw : 0 ≤ w) (n : (t.T w).Neutral) :
    s.D.sub.mem (X := n.inN) (l.kernel w a) :=
  (h.opt.D_mem _).mpr (h.sec.core_ker hw a)

theorem kernel_eval (a : Profile G) {w} (hw : 0 ≤ w) (n : (t.T w).Neutral) (z) :
    s.D.eval z (X := n.inN) (l.kernel w a) = l.kernel w (a.right z) :=
  (h.opt.D_eval z _).trans (h.sec.act_ker hw a z)

theorem kernel_answer (hs : s.D.Structured) (x : s.D.Pt)
    (a : Profile G) {w} (hw : 0 ≤ w) (n : (t.T w).Neutral) :
    WireClass.all.Answer s.D.sub x.toPoint (X := n.inN)
      (l.kernel w a) (s.D.wsp x (X := n.inN) (l.kernel w a)) :=
  h.here.wsp (X := n.inN) (p := l.kernel w a) (hs.clear x) (h.kernel_mem a hw n)

theorem knell_of_wsp (hs : s.D.Structured) (x y : s.D.Pt) (a : Profile G)
    (e : ∃ᶠ w in atTop, ∀ n : (t.T w).Neutral,
      s.D.wsp x (X := n.inN) (l.kernel w a) = s.D.wsp y (X := n.inN) (l.kernel w a)) :
    Knell l (s := s) x y a := by
  refine (e.and_eventually (eventually_ge_atTop 0)).mono ?_
  rintro w ⟨eq,hw⟩ n
  exact ⟨_, h.kernel_answer hs x a hw n, (eq n).symm ▸ h.kernel_answer hs y a hw n⟩

variable [IntervalAPI] [TotalKit R] [T2Space G] [SecondCountableTopology G] [CampBudget]

theorem determination (hs : s.D.Structured) : KernelDetermination l s := by
  intro x y e
  have eq : x.toPoint = y.toPoint := by
    obtain ⟨z,rfl,u,rfl,E⟩ := h.whisper hs.toSeparated (x := x) (y := y)
      (K := {1}) isCompact_singleton (fun U o k => by
        obtain ⟨a,p,t,F⟩ := e U (o.mem_nhds (k rfl)) 1 one_pos
        exact ⟨a,p,(Profile.thin_one.mp t).1,h.knell_of_wsp hs x y a F⟩)
    rwa [s.D.actPoint_one,s.D.actPoint_one] at E
  exact WireSys.SubRightAct.Pt.injective eq

end OAI.NumberTheory.Langlands.FundamentalCurve.Weather
