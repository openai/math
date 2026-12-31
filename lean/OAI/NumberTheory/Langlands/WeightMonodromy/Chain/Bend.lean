module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Scoped
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.FullPrice
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.Optic

/-!
# Deformation in the multiplication-chain experiment

Interfaces for Paper 7, K. A job is carried out in an auxiliary field
of adequate log width. The two-letter bench has an anchor and drive,
each on its own sector. The target price gap concerns reading
the final value of the multiplication chain after an initial reading.
K1 reduces the full-price estimate to this.

K2 is about a chord in profile space. The deformation comes with
propagation rules in the meter. At the interpolated point, an
adjoining of rear height is required to show large shear displacement.
K4 shows this displacement bound. K3 shows that the deformation and its
displacement bound imply the price gap.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

open EN

variable {B : Bank} {p : ℕ} [Fact p.Prime]

structure Bench (O : Optic B p .zoom) (J : Job) where
  A : Sample p 0
  wide : J.width ≤ A.width
  i : ℕ
  k : ℕ
  apart : i ≠ k

variable {J : Job} {O : Optic B p .zoom}

namespace Bench

variable (w : Bench O J)

def x := leaf w.i J.anchor w.A
def y := leaf w.k J.drive w.A
def link : ℕ → Ω → w.A := J.t.chain J.m w.x w.y
def z := w.link J.m

/-- Product before fragmenting. -/
def full (j : ℕ) := w.x * w.y ^ j
def result := w.full J.m

abbrev field : AL := labOf w.A

def probe (f : Image) : Em B.geo w.field := O.plain w.A f
abbrev read (M : Model B) (a : Ω → w.A) (f : Image) : Prop :=
  M.Read (w.probe f) a

def ask (M : Model B) (f g : Image) : Prop :=
  w.read M w.x f ∧ w.read M w.y g

def start (M : Model B) : Prop :=
  w.ask M J.initial 0 ∧ w.read M w.z J.demand

def Gap : Prop :=
  J.goal + cap J.δ (w.probe J.initial) ≤ price J.δ w.start

/-- Full negative-log band in the auxiliary field. -/
def band := Icc J.base (J.base + w.A.width)

/-- The mask after adjoining rear. On scoped masks on s this is also
a sum of masks. -/
def wrap (s : Set Angle) (R : ℝ) (f : Image) :=
  f ⊔ rect sᶜ w.band R

abbrev pair := w.field.prod w.field

def state (f g : Image) : State B.geo w.pair.lab :=
  (w.probe f).state ⊗ₑ (w.probe g).state

def warmState (R : ℝ) (f g : Image) :=
  w.state (w.wrap J.anchor R f) (w.wrap J.drive R g)

def port : w.pair → w.A :=
  fun z => (z.1 : w.A) * (z.2 : w.A) ^ J.m

end Bench

/-- Deformation. Chord starts at the chain pricing question, ends at
the z-stage, with interpolation stage u. -/
structure Bend (J : Job) where
  τ : ℝ
  zA : Image
  zB : Image
  zout : Image
  uA : Image
  uB : Image
  pad : Image
  plus : Image

namespace Bend

variable (D : Bend J)

def uout := (1 - D.τ) • J.demand + D.τ • D.zout
def vB := D.uB + J.boost

structure Valid : Prop where
  time : D.τ ∈ Icc 0 1
  zA : Scoped J J.anchor D.zA
  zB : Scoped J J.drive D.zB
  zout : Scoped J J.home D.zout
  chordA : D.uA = (1 - D.τ) • J.initial + D.τ • D.zA
  chordB : D.uB = D.τ • D.zB
  pad : Scoped J J.home D.pad
  plus : Scoped J J.home D.plus
  gain : ∀ x, |D.plus x - D.pad x| ≤ rect J.home (J.band 1) J.b x

variable (w : Bench O J)

/-- Propagation assertions of the deformation. -/
structure Rules : Prop where
  endpoint (M) : w.ask M D.zA D.zB → w.read M w.z D.zout
  base (M) : w.ask M D.uA D.uB → w.read M w.result D.pad
  boost (M) : w.ask M D.uA D.vB → w.read M w.result D.plus
  recover (M) : w.ask M D.uA D.uB → w.read M w.z D.uout →
    w.read M w.result D.plus

/-- Large shear displacement. -/
def Impulse : Prop :=
  ∀ R : ℝ, 0 ≤ R →
    (2 - 1000 * J.ε) * (J.b ^ 2 * J.area) ≤
      miss (w.probe D.plus) (w.warmState R D.uA D.uB) w.port ^ 2

end Bend

end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
