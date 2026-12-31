module

public import OAI.NumberTheory.Langlands.Mor.QuotIso
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.PortProfile
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.InterpolationPhase
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.QLoss
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.KernelSource.Good
public import OAI.NumberTheory.Langlands.FundamentalCurve.Jet.Basic

/-!
# Common packet API (without jets)

`PacketLaws` packages P1 results on kernels on both sorts of port; no fullness assumed.
`SlotLaws` adds the consequences of affine kernel costs under fullness, especially
the slot evaluation epimorphism (`fc:orb:slot`). Specialization is also recorded
at fitting widths (endpoint included), by approximation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Jet

open ArithmeticIntersections Arith Filter Topology
open scoped Ac

variable {R : Arith} {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
variable {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
  [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]

variable (l : t.Label G)

structure WideEnough : Prop where
  thick (B : Box L) (w) : (Port.slot B).Thick l w B.profile
  dense {P₀ : Port L} {u : ℝ} {f : Profile G} : 0 < u → f.mass ≤ u → P₀.Fits u f →
    ∃ g : ℕ → Profile G, Tendsto g atTop (𝓝 f) ∧
      ∀ n, (g n).mass < u ∧ P₀.Thick l u (g n)

/-- Setup for jets; holds in a phase system (`SetupAPI`). -/
structure Setup (m : Sample P G) : Prop extends WideEnough l where
  tape : t.Valid
  label : l.Valid
  separation : l.Separation
  good : (jetSource l).Good m 1

class SetupAPI : Prop where
  phase : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : PrimeMotion P G},
    l.Phase m → Setup l m.sample ∧ ∀ f, l.Regular f → Firm l f

section

variable [Ambient R] [T2Space G] [SecondCountableTopology G] [SetupAPI]
variable {l} {m : PrimeMotion P G}

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.jetSetup (h : l.Phase m) :
    Setup l m.sample := (SetupAPI.phase h).1

theorem _root_.OAI.NumberTheory.Langlands.ArithmeticIntersections.Tape.Label.Phase.firm (h : l.Phase m) {f} :
    l.Regular f → Firm l f := (SetupAPI.phase h).2 f

end

/-- Kernel laws common to the two ports. -/
structure PacketLaws : Prop extends WideEnough l where
  anti {P₀ : Port L} {w} : P₀.Valid w → Antitone (P₀.F l w)
  dist_le {P₀ : Port L} {w} : P₀.Valid w → ∀ f g,
    dist (P₀.F l w f) (P₀.F l w g) ≤ t.mult * dist f g
  rank {P₀ : Port L} {w f} : P₀.Fits w f →
    rk (P₀.F l w f) = (P₀.S t w).rank - t.mult * f.mass
  zero {P₀ : Port L} {w} : P₀.Valid w → P₀.F l w 0 = ⊤
  visible {P₀ : Port L} {w f} : P₀.Valid w → (P₀.S t w).Visible (P₀.F l w f)
  rational {P₀ : Port L} {w f} : P₀.Valid w → l.Regular f →
    (P₀.S t w).Rational (P₀.F l w f)
  rad {P₀ : Port L} {w w' f p} : P₀.Fits w f → p ∈ t.uses → w ≤ w' →
    (P₀.radG t p w w').QuotIso (P₀.F l w f) (P₀.F l w' f)
  res {P₀ P₁ : Port L} {w f} : P₀.Fits w f → P₁ ≤ P₀ → P₁.Fits w f →
    (P₀.resG P₁ t w).QuotIso (P₀.F l w f) (P₁.F l w f)
  slotK_bot (B w) : l.slotK B w B.profile = ⊥

namespace PacketLaws

variable {l} {P₀ P₁ : Port L} {f : Profile G} {w w' : ℝ}

theorem radIso (h : PacketLaws l) (hf : P₀.Fits w f) (hr : l.Regular f)
    {p} (hp : p ∈ t.uses) (hw : w ≤ w') :
    (P₀.S t w).QIso (P₀.S t w') (P₀.rad t p w w') (P₀.F l w f) (P₀.F l w' f) :=
  ⟨h.rational hf.valid hr, h.rational (hf.up hw).valid hr,
    (h.rad hf hp hw).1, (h.rad hf hp hw).2⟩

theorem resIso (h : PacketLaws l) (hf : P₀.Fits w f) (hr : l.Regular f)
    (hle : P₁ ≤ P₀) (hf' : P₁.Fits w f) :
    (P₀.S t w).QIso (P₁.S t w) (P₀.res P₁ t w) (P₀.F l w f) (P₁.F l w f) :=
  ⟨h.rational hf.valid hr, h.rational hf'.valid hr,
    (h.res hf hle hf').1, (h.res hf hle hf').2⟩

end PacketLaws

/-- Isomorphism between specialized quotients on windows at a place. -/
def WindowIso {v : R.Place} (s : Specialization v) (A B : R.Bundle)
    (u : Mor A.obj B.obj) (X : A.Cut) (Y : B.Cut) : Prop :=
  ∀ a b, ((v.reduce a b).map u).QuotIso (s.sp a b A X) (s.sp a b B Y)

structure SlotLaws : Prop extends PacketLaws l where
  affine_slot {B : Box L} {f w w'} :
    l.Regular f → f ≤ B.profile →
    (t.S B w').coDeg (l.slotK B w' f) - (t.S B w).coDeg (l.slotK B w f) =
      t.mult * f.moment * (w' - w)
  affine {P₀ : Port L} {f w w'} :
    Firm l f → P₀.Broad w f → P₀.Broad w' f →
    (P₀.S t w').coDeg (P₀.F l w' f) - (P₀.S t w).coDeg (P₀.F l w f) =
      t.mult * f.moment * (w' - w)
  res_range {P₀ P₁ : Port L} {w f} :
    Firm l f → P₀.Broad w f → P₁ ≤ P₀ → P₁.Broad w f →
    (P₀.res P₁ t w).range ⊔ (P₁.S t w).sat (P₁.F l w f) = ⊤
  res_degree {P₀ P₁ : Port L} {w f} :
    Firm l f → P₀.Broad w f → P₁ ≤ P₀ → P₁.Broad w f →
    (P₀.S t w).coDeg (P₀.F l w f) = (P₁.S t w).coDeg (P₁.F l w f)
  ev_epic {B : Box L} {w} : B.mass < w → (t.ev B w).Epic
  res_window {P₀ P₁ : Port L} {w f} :
    P₀.Fits w f → P₁ ≤ P₀ → P₁.Fits w f →
    ∀ {v : R.Place} (s : Specialization v) [s.Good],
      WindowIso s (P₀.S t w) (P₁.S t w) (P₀.res P₁ t w) (P₀.F l w f) (P₁.F l w f)

class PacketAPI : Prop where
  packetLaws : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → PacketLaws l

class SlotAPI : Prop extends PacketAPI where
  slotLaws : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → t.Full → SlotLaws l

/-! A common transfer statement for slot and tape packets. -/

variable (port : Port L)

/-- Radix loss supported at its prime (on broad firm packets). -/
def RadLoss : Prop :=
  ∀ {w w' f p}, Firm l f → port.Broad w f → p ∈ t.uses → w ≤ w' →
    (port.S t w').LossAt (P.place p) (port.rad t p w w') (port.F l w' f)

/-- Specialized radices give quotient isomorphisms on coprime windows (even at endpoint). -/
def RadWindow : Prop :=
  ∀ {w w' f p}, port.Fits w f → p ∈ t.uses → w ≤ w' →
    ∀ {v : R.Place}, v.Coprime (P.place p) → ∀ (s : Specialization v) [s.Good],
    WindowIso s (port.S t w) (port.S t w') (port.rad t p w w') (port.F l w f) (port.F l w' f)

class RadTransferAPI : Prop where
  slotLoss : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → ∀ B, RadLoss l (.slot B)
  radWindow : ∀ {R : Arith} [Ambient R] {P : PrimePlaces R} {L : ℝ} {t : Tape P L}
    {G : Type} [Group G] [TopologicalSpace G] [MeasurableSpace G]
    [BorelSpace G] [IsTopologicalGroup G] [CompactSpace G]
    [T2Space G] [SecondCountableTopology G] {l : t.Label G} {m : Sample P G},
    Setup l m → ∀ port, RadLoss l port → RadWindow l port

theorem Setup.packetLaws [Ambient R] [T2Space G] [SecondCountableTopology G]
    [PacketAPI] {l : t.Label G} {m : Sample P G} (h : Setup l m) :
    PacketLaws l := PacketAPI.packetLaws h

theorem Setup.slotLaws [Ambient R] [T2Space G] [SecondCountableTopology G]
    [SlotAPI] {l : t.Label G} {m : Sample P G} (h : Setup l m) :
    t.Full → SlotLaws l := SlotAPI.slotLaws h

end OAI.NumberTheory.Langlands.FundamentalCurve.Jet
