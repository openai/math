module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.GenericAPI
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Rd
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.SectionLaws
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Sample.Action.CoreAction
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Screen
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Separation.SeparationClips
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Regular

/-!
# Jet grade degree upper bound and consequences of equality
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

theorem Setup.regular_iff [Ambient R] (h : Setup l m) {f : Profile G} {w}
    (hf : port.Broad w f) :
    l.Regular f ↔ (port.S t w).Rational (port.F l w f) := by
  cases port with
  | tape =>
    have i : l.Interpolates := fun _ hw => h.good.rk_ker hw
    exact (i.kernel_rat_iff h.label h.tape hf).symm
  | slot B =>
    exact ⟨fun hr => hr B w, h.label.regular_of_fit h.tape hf⟩

structure Docket [Ambient R] (l : t.Label G) (m : Sample P G) : Prop extends Setup l m where
  gen : GenericLaws l m
  slots : SlotLaws l
  act : m.Action
  sec : (jetSource l).SectionLaws m
  loss (port : Port L) : RadLoss l port

namespace Port

structure Solid (q : Port L) (l : t.Label G) (w : ℝ) (f : Profile G) : Prop extends Firm l f where
  broad : q.Broad w f

variable {w w' : ℝ} {f : Profile G}

theorem Thick.solid (hf : port.Thick l w f) : port.Solid l w f := ⟨hf.toFirm,hf.broad⟩

theorem Solid.fits (hf : port.Solid l w f) : port.Fits w f := hf.broad.fits

theorem Solid.up (hf : port.Solid l w f) (le : w ≤ w') : port.Solid l w' f :=
  ⟨hf.toFirm,hf.broad.up le⟩

end Port

namespace Docket

variable [Ambient R] (h : Docket l m)
include h
variable {C : R.Bundle} {Y : C.Cut} {f a b : Profile G} {port' : Port L}
variable {u v w k : ℝ} {p q : Nat.Primes}

local notation "S" => port.S t
local notation "T" w:arg => C.tensor (port.S t w)
local notation "F" => port.F l
local notation "D" w:arg f:arg => port.D l w f C
local notation "J" w:arg f:arg => jet l m port w f C Y
local notation "Γ" w:arg => KernelSource.sections (jetSource l) m w C Y

def due (l : t.Label G) (port : Port L) (w : ℝ) (f : Profile G) (C : R.Bundle) (Y : C.Cut) :=
  rk Y * (port.S t w).coDeg (port.F l w f) + t.mult * f.moment * C.rd Y

structure Paid (l : t.Label G) (m : Sample P G) (port : Port L) (w : ℝ) (f : Profile G)
    (C : R.Bundle) (Y : C.Cut) : Prop where
  rational : (C.tensor (port.S t w)).Rational (jet l m port w f C Y)
  eq : (C.tensor (port.S t w)).rd (jet l m port w f C Y) -
    (C.tensor (port.S t w)).rd (port.D l w f C) = due l port w f C Y

theorem mult : 0 < t.mult := h.good.source.mult_pos

theorem den (hf : port.Solid l w f) (C : R.Bundle) :
    (C.tensor (S w)).Rational (port.D l w f C) :=
  (h.slots.rational hf.fits.valid hf.regular).left_cyl _

section

variable (hf : port.Solid l w f) (hy : m.Code C Y)
include hf hy

private theorem screen (hr : (T w).Rational (J w f)) :
    Screen C (S w) (F w) (J w f) (fun a => l.Regular a ∧ a ≤ f) t.mult (rk Y) (C.rd Y) where
  splits := (h.separation.splits h.tape h.label).restrict _ (fun _ _ _ _ l _ => l.trans)
  nonneg := h.mult.le
  anti := h.slots.anti hf.fits.valid
  rat ha := h.slots.rational hf.fits.valid ha.1
  rank ha := h.slots.rank (hf.fits.mono ha.2)
  ratX := hr
  thin z := by
    have d := h.sec.d_act hy.core z
    rw [← hy.rational.coe_rd, ← EReal.coe_mul] at d
    refine ⟨_, Bundle.d_ne_bot.mp (by rw [d]; exact EReal.coe_ne_bot _), h.act.rk_act hy.core z, ?_, ?_⟩
    · rw [Bundle.rd, d, EReal.toReal_coe]
    intro ε hε
    obtain ⟨_,hu,_,hc,k⟩ := h.gen.thin hy.core ε hε
    filter_upwards [Profile.edge_valid _ z, Profile.edge_thin _ z hu hc] with i hi e
    have hb := hf.fits.mono hi.2.1.2
    rw [(h.gen.layers hi.2.2 hb).grade hy.core hi.2.1.2 hf.fits]
    exact k hi.2.2 hb e

local notation "gr" a:arg b:arg => grCut (D w b) (D w a) (J w f)
local notation "Δ" => Screen.slack C (S w) (F w) (J w f) t.mult (rk Y) (C.rd Y)

private theorem gr_zero (ha : a ≤ f) : gr 0 a = J w a := by
  rw [h.gen.D_zero hf.fits.valid, grCut_hi_top, (h.gen.lift hf.fits).restrict hy.core ha]

private theorem slack : Δ 0 f = due l port w f C Y - ((T w).rd (J w f) - (T w).rd (D w f)) := by
  rw [Screen.slack, h.gr_zero hf hy le_rfl, h.slots.zero hf.fits.valid, Bundle.rd_top,
    tsub_zero]
  rfl

variable [TiltAPI]

theorem le_due (hr : (T w).Rational (J w f)) :
    (T w).rd (J w f) - (T w).rd (D w f) ≤ due l port w f C Y := by
  rw [← sub_nonneg, ← h.slack hf hy]
  exact (h.screen hf hy hr).bound ⟨h.label.regular_zero h.tape, bot_le⟩
    ⟨hf.regular, le_rfl⟩ bot_le

theorem layers_paid (hp : Paid l m port w f C Y) (hab : a ≤ b) (hbf : b ≤ f)
    (ha : (S w).Rational (F w a)) (hb : (S w).Rational (F w b)) :
    (T w).Rational (J w b) ∧
    (T w).Rational (layer l m port w a b C Y) ∧
    (T w).rd (layer l m port w a b C Y) - (T w).rd (D w b) =
      rk Y * ((S w).rd (F w a) - (S w).rd (F w b)) +
      t.mult * (b-a).moment * C.rd Y ∧
    (T w).sat (J w b) ⊔ (T w).sat (D w a) = (T w).sat (J w a) := by
  have s := h.screen hf hy hp.rational
  have e : Δ 0 f = 0 := by rw [h.slack hf hy, hp.eq, sub_self]
  have af := hab.trans hbf
  have p := (h.regular_iff (hf.broad.mono af)).mpr ha
  have q := (h.regular_iff (hf.broad.mono hbf)).mpr hb
  have z := h.label.regular_zero h.tape
  have k := (s.tight ⟨z,bot_le⟩ ⟨q,hbf⟩ ⟨hf.regular,le_rfl⟩ bot_le hbf e.le).1
  obtain ⟨_,d,i⟩ := s.tight ⟨z,bot_le⟩ ⟨p,af⟩ ⟨q,hbf⟩ bot_le hab k.le
  rw [← h.gr_zero hf hy hbf, ← h.gr_zero hf hy af,
    ← (h.gen.layers hab (hf.fits.mono hbf)).grade hy.core hbf hf.fits]
  exact ⟨s.grade ⟨z,bot_le⟩ ⟨q,hbf⟩, s.grade ⟨p,af⟩ ⟨q,hbf⟩,
    (sub_eq_zero.mp d).symm, i⟩

end

end Docket

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
