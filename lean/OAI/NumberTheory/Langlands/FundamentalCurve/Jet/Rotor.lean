module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.MotionAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws


/-!
# Core tests
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable {l : t.Label G} {m : Sample P G}
variable {port : Port L}

structure Rotor [Ambient R] (l : t.Label G) (m : Sample P G) : Prop where
  setup : Setup l m
  laws : SpecializationLaws l m
  sec : (jetSource l).SectionLaws m
  action : m.Action
  recov : RecoveryLaws l

namespace Rotor

variable [Ambient R] (h : Rotor l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {a b f g : Profile G}
variable {p : Nat.Primes} {e : P.Eval p} {w x y : ℝ} {z z' : TimeGroup G}

local notation:max "s" => P.spec p
local notation:max "v" => P.place p
local notation:max "T" => t.T w
local notation:max "J" f:arg => jet l m port w f C Y
local notation:max "D" f:arg => port.D l w f C
local notation:max "S" => port.S t w
local notation:max "sp" => P.sp p x y (C.tensor (port.S t w))


theorem good (hp : p ∈ t.uses) : Specialization.Good s := h.setup.tape.places.spec hp

theorem grade (hp : p ∈ t.uses) (hy : m.Core C Y) (fit : port.Fits w f)
    (le : a ≤ b) (hb : b ≤ f) :
    grCut (sp (D b)) (sp (D a)) (sp (J f)) = sp (grCut (D b) (D a) (J f)) := by
  have := h.good hp
  rw [(h.laws.layers le (fit.mono hb)).grade hy hb fit]
  exact (h.laws.places fit hy s).grade le hb x y

theorem test (hy : m.Core C Y) :
    TestLaws l C (fun z => m.act C z Y) (fun B w => slotJet l m B w C Y) where
  continuous := hy.continuous
  rank z := (h.action.rk_act hy z).trans (h.action.rk_act hy 1).symm
  cross {_ _ _ _} u {_ _} hp n := h.laws.slot_cross u hp n hy
  grade {B} u {_ _} le hb _ hp _ _ := h.grade (port := .slot B) (w := u) hp hy le_rfl le hb
  thin ε pos := by
    obtain ⟨_,u,_,hc,q⟩ := h.laws.thin hy ε pos
    refine ⟨_,u,_,hc,?_⟩
    intro B w' a b z le hb thin
    have fit : (Port.slot B).Fits w' (B.profile (G := G)) := le_rfl
    have g := (h.laws.layers le (fit.mono hb)).grade hy hb fit
    simpa only [slotJet,g] using! q le (fit.mono hb) thin

theorem tested (hy : m.Core C Y) : Tested l C (fun z => m.act C z Y) :=
  ⟨_, h.test hy⟩

theorem kernel (hz : CoreStab m p e z) (hw : 0 ≤ w) (f : Profile G) :
    e.tanDist s T (l.kernel w f) (l.kernel w (f.right z)) = 0 := by
  have q := hz _ _ (h.sec.core_ker hw f)
  rw [h.sec.act_ker hw] at q
  exact q

theorem of_match (hit : Match l p e z z') : CoreStab m p e (z⁻¹ * z') := by
  intro C Y hy
  have q := hit _ _ (h.tested (hy.act_core z⁻¹))
  rwa [← h.action.act_mul hy, ← h.action.act_mul hy,inv_mul_cancel,hy.act_one] at q

theorem pitch_exists (hp : p ∈ t.uses) (e : P.Eval p) :
    ∃ g, CoreStab m p e (pitch p g) := by
  obtain ⟨g,_,q⟩ := h.recov.pitch_match p hp e
  exact ⟨g,by simpa using h.of_match q⟩

variable [TangentAPI] (hp : p ∈ t.uses)
include hp

theorem local_pitch {g} (rule : l.LocalAt p g) :
    CoreStab m p e (pitch p (g e)) := by
  intro C Y hy
  have := h.good hp
  simpa [hy.act_one] using (h.recov.estimate _ _ (h.tested hy)).pitch hp rule e 1

def stab (e : P.Eval p) : Subgroup (TimeGroup G) where
  carrier := {z | CoreStab m p e z}
  one_mem' := by
    have := h.good hp
    intro C Y hy
    rw [hy.act_one, Place.Eval.tanDist_self]
  mul_mem' := by
    have := h.good hp
    intro z z' hz hz' C Y hy
    rw [h.action.act_mul hy]
    refine le_antisymm ((e.tanDist_triangle s C _ (m.act C z Y) _).trans_eq ?_)
      (e.tanDist_nonneg ..)
    rw [hz C Y hy,hz' _ _ (hy.act_core z),add_zero]
  inv_mem' := by
    intro z hz C Y hy
    rw [e.tanDist_comm]
    have q := hz _ _ (hy.act_core z⁻¹)
    rwa [← h.action.act_mul hy, inv_mul_cancel, hy.act_one] at q

theorem closed : IsClosed {z | CoreStab m p e z} := by
  have := h.good hp
  simp only [CoreStab, Set.ofPred_forall]
  exact isClosed_iInter fun C => isClosed_iInter fun _ => isClosed_iInter fun hy =>
    isClosed_eq (continuous_iff_continuousAt.mpr (fun z =>
      e.tendsto_tanDist_of_tendsto s C tendsto_const_nhds (hy.continuous.tendsto z)))
      continuous_const

end Rotor

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
