module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Bench.LayerArrow
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.LayerCylinder
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.OptimizationAPI
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.VisiblePP
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.Map
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

/-!
# Generic jet laws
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

namespace Bench

variable [Ambient R] (h : Bench l m)
include h
variable {A C : R.Bundle} {X : A.Cut} {Y Z : C.Cut}
variable {p q : Nat.Primes} {u v w k : ℝ} {a b f : Profile G}
variable {port' : Port L}

local notation "D" => port.D l
local notation "J" => jet l m port
local notation "B" => baseImage l m port
local notation "V" => approx l m port
local notation "Γ" => KernelSource.sections (jetSource l) m
local notation "r" => t.mult * f.mass

theorem visD (hw : port.Valid w) (f : Profile G) (C : R.Bundle) :
    (C.tensor (port.S t w)).Visible (D w f C) :=
  (h.pkt.visible (f := f) hw).left C

theorem visible (hf : port.Fits w f) (hy : m.Core C Y) :
    (C.tensor (port.S t w)).Visible (J w f C Y) := by
  refine (h.lim hf hy).induct (fun _ T => (C.tensor (port.S t w)).Visible T)
    ((Bundle.isClosed_visible _).preimage continuous_snd) ?_
  rintro Z _ ⟨⟨hz,p,-,u,hw,hu,rfl⟩,-⟩
  have hc : (C.tensor (t.T u)).Visible (Γ u C Z) :=
    (Bundle.d_ne_bot.mp (by
      rw [show (C.tensor (t.T u)).d (Γ u C Z) = 0 from h.sec.clear_sections hu hz]
      simp)).visible
  have hi : (C.tensor (port.S t w)).Integral (C.tensor (port.S t u))
      (C.gen ◁ₐ port.radG t p w u) := C.integral_aid.tensor (Bundle.integral_map ..)
  have he : (C.tensor (t.T u)).Integral (C.tensor (port.S t u))
      (C.gen ◁ₐ port.evG t u) := C.integral_aid.tensor (Bundle.integral_map ..)
  rw [approx, baseImage, ← hi.map_lift, ← he.map_lift]
  exact ((hc.push _ _).sup (h.visD (hf.up hw).valid _ _)).pull _ _

theorem lift (hf : port.Fits w f) : LiftLaws l m port w f where
  fits := hf
  isJet := h.criterion hf
  unique hy := h.unique hf hy
  den_le := h.D_jet hf
  gap_le := h.gap_le hf
  visible := h.visible hf
  image_le := h.image_le hf
  image_eq hy := h.image_eq hf hy.core
  rad := h.rad hf
  res := h.res hf
  restrict := h.restrict hf
  congr := h.congr hf

variable [T2Space G]

theorem layers (hab : a ≤ b) (hb : port.Fits w b) : LayerLaws l m port w a b where
  le := hab
  fits := hb
  den_le := h.D_layer hab hb
  visible hy := (h.visible hb hy).inf (h.visD hb.valid _ _)
  grade hy hbf hf := h.grade hab hbf hf hy
  rank := h.rank_layer hab hb
  gap_layer := h.gap_layer hab hb
  dist_layer := h.dist_layer hab hb
  mono := h.mono_layer hb
  inf := h.inf hab hb
  sup := h.sup hab hb
  push := h.push_layer hab hb
  pull := h.pull_layer hab hb
  gap_push := h.gap_push hab hb
  clear := h.clear hab hb
  cyl := h.wrap_layer hb

theorem generic : GenericLaws l m where
  packet := h.pkt
  dense := h.core_dense
  lift := h.lift
  layers := h.layers
  thin := h.thin
  tape hy hf := (h.core_act hy hf 1).1
  act hy hf z := (h.core_act hy hf z).2

end Bench

variable [PacketAPI] [KernelAPI] [OptimizationAPI]

theorem Setup.bench [Ambient R] [T2Space G] [SecondCountableTopology G]
    (h : Setup l m) : Bench l m where
  toSetup := h
  pkt := h.packetLaws
  opt := h.good.optimizerLaws
  sec := h.good.sectionLaws
  pair := h.good.pair h.good
  error {_ _} hy {_} hε := (KernelAPI.jet 1 hy hε).mono fun _ he => he h.good

theorem genericAPI : GenericAPI where
  genericLaws h := h.bench.generic

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
