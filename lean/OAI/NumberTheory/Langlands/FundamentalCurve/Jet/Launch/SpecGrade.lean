module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.DegreeAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.OnSup
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WindowRat
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PacketDensity
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericLaws.GenericMore
import OAI.NumberTheory.Langlands.RankedLimit

/-!
# Specializing tight packet restrictions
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

structure Launch [Ambient R] (l : t.Label G) (m : Sample P G) : Prop extends DegreeLaws l m where
  setup : Setup l m
  sec : (jetSource l).SectionLaws m
  radwin : ∀ port, RadWindow l port

namespace Launch

variable [Ambient R] (h : Launch l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {f a b : Profile G} {port' : Port L}
variable {u x y w k : ℝ} {p q : Nat.Primes}

local notation "S" => port.S t
local notation "T" w:arg => C.tensor (port.S t w)
local notation "F" => port.F l
local notation "D" w:arg f:arg => port.D l w f C
local notation "J" w:arg f:arg => jet l m port w f C Y
local notation "Γ" w:arg => KernelSource.sections (jetSource l) m w C Y

variable {v : R.Place} (s : Specialization v) [s.Good]

theorem zero (hf : port.Fits w f) (hy : m.Core C Y) (hz : f.mass ≤ 0) :
    D w f = ⊤ ∧ J w f = ⊤ := by
  have e : D w f = ⊤ := by rw [Port.D, h.packet.top hf hz, AF.sub_top]
  exact ⟨e, top_unique (e ▸ (h.lift hf).den_le hy)⟩

theorem onSup_thick (hf : port.Thick l w f) (hy : m.Code C Y) (ha : a ≤ f)
    (ra : l.Regular a) : OnSup s x y (T w) (J w f) (D w a) := by
  have ta := h.packet.rational hf.fits.valid ra
  apply OnSup.sat (h.thick hf hy).rational (ta.left_cyl C)
  rw [(h.lift hf.fits).restrict hy.core ha]
  exact (h.thick hf hy).restrict ha le_rfl ta (h.packet.rational hf.fits.valid hf.regular)

variable [T2Space G] [SecondCountableTopology G]

theorem onSup_code (hf : port.Fits w f) (hy : m.Code C Y) (ha : a ≤ f) :
    OnSup s x y (T w) (J w f) (D w a) := by
  rcases le_or_gt f.mass 0 with hz|hp
  · rw [(h.zero hf hy.core hz).2]
    exact OnSup.le le_top
  obtain ⟨g,hg,r⟩ := h.setup.double le_rfl hf hf hp
  exact OnSup.dense h.setup.tape h.setup.label h.setup.separation
    (h.packet.continuous hf.valid) hg (fun n => (r n).2.1.regular)
    (h.tendsto_profile hf (Eventually.of_forall fun n => (r n).2.1.fits) hy.core hg)
    (fun n _ => h.onSup_thick s (r n).2.1 hy) ha

theorem onSup (hf : port.Fits w f) (hy : m.Core C Y) (ha : a ≤ f) :
    OnSup s x y (T w) (J w f) (D w a) := by
  obtain ⟨Z,hz,r⟩ := h.dense hy
  exact OnSup.limit
    (h.tendsto_cut hf hy (Eventually.of_forall fun n => (r n).1.core) hz)
    tendsto_const_nhds
    (fun n => h.onSup_code s hf (r n).1 ha)

local notation "sp" => s.sp x y (T w)

theorem restrict (hf : port.Fits w f) (hy : m.Core C Y) (ha : a ≤ f) :
    sp (J w f) ⊔ sp (D w a) = sp (J w a) := by
  rw [← (h.lift hf).restrict hy ha]
  exact h.onSup s hf hy ha

theorem grade (hf : port.Fits w f) (hy : m.Core C Y) (ha : a ≤ b) (hb : b ≤ f) :
    grCut (sp (D w b)) (sp (D w a)) (sp (J w f)) =
      sp (layer l m port w a b C Y) := by
  rw [← (h.layers ha (hf.mono hb)).grade hy hb hf]
  exact (h.onSup s hf hy hb).grade (h.onSup s hf hy (ha.trans hb))
    ((tLeft C.gen).sub_mono (h.packet.anti hf.valid ha))

omit [T2Space G] [SecondCountableTopology G]

local notation "A" => C.tensor (t.T w)
local notation "E" => Mor.push (AF.map (v.reduce x y) (C.obj ◁ₐ port.ev t w))
  (s.sp x y (C.tensor (t.T w)) (Γ w))

theorem eval_thick (hf : port.Thick l w f) (hy : m.Code C Y) (lo : SlopeLower C Y k)
    (hw : 0 ≤ w) (hm : f.mass < w + k) :
    E ⊔ sp (D w f) = sp (J w f) := by
  have d : (A).d (Γ w) = 0 := h.sec.clear_sections hw hy.core
  have r : (A).Rational (Γ w) := Bundle.d_ne_bot.mp (by rw [d]; simp)
  have d' : (T w).Rational (D w f) := (h.packet.rational hf.fits.valid hf.regular).left_cyl C
  rw [s.sp_of_sat _ _ r, s.sp_of_sat _ _ d', s.sp_of_sat _ _ (h.thick hf hy).rational,
    ← (v.reduce_rightExact x y).sub_push, ← (v.reduce_rightExact x y).sub_sup,
    (h.thick hf hy).eval lo hw hm]

attribute [local instance] RankMetric.topologicalLattice

theorem eval (hf : port.Fits w f) (hy : m.Code C Y) (lo : SlopeLower C Y k)
    (hw : 0 ≤ w) (hm : f.mass ≤ w + k) :
    E ⊔ sp (D w f) = sp (J w f) := by
  rcases le_or_gt f.mass 0 with hz|hp
  · obtain ⟨e,q⟩ := h.zero hf hy.core hz
    rw [e,q,s.sp_top,sup_top_eq]
  obtain ⟨g,hg,r⟩ := h.setup.double le_rfl hf hf hp
  have c := s.continuous_sp x y (T w)
  have d := Port.continuous_D (h.packet.continuous hf.valid) C
  have j := h.tendsto_profile hf (Eventually.of_forall fun n => (r n).2.1.fits) hy.core hg
  exact tendsto_nhds_unique_of_eventuallyEq
    (tendsto_const_nhds.sup_nhds ((c.comp d).continuousAt.tendsto.comp hg))
    (c.continuousAt.tendsto.comp j)
    (Eventually.of_forall fun n => h.eval_thick s (r n).2.1 hy lo hw ((r n).1.trans_le hm))

end Launch

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
