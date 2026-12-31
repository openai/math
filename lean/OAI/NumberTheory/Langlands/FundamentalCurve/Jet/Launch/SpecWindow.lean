module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.SpecializationAPI
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Launch.SpecGrade
import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.WindowIso.WindowIsoTensor

/-!
# Window isomorphisms on jets from those on denominators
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

variable [T2Space G] [SecondCountableTopology G]

theorem places (hf : port.Fits w f) (hy : m.Core C Y) :
    PlaceLaws l m port w f C Y s where
  eval hy lo hw hm _ _ := h.eval s hf hy lo hw hm
  restrict ha _ _ := h.restrict s hf hy ha
  grade ha hb _ _ := h.grade s hf hy ha hb
  res le hf' := (h.slots.res_window hf le hf' s).tensor_larger (h.packet.res hf le hf')
    ((h.lift hf').den_le hy) ((h.lift hf).res hy le hf')
  rad le hp hv := (h.radwin port hf hp le hv s).tensor_larger (h.packet.rad hf hp le)
    ((h.lift (hf.up le)).den_le hy) ((h.lift hf).rad hy hp le)

end Launch

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
