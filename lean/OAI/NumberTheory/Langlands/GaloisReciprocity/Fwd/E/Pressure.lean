module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Packet
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Physics.Price
public import OAI.NumberTheory.Langlands.Noise.API
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Nest
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Pitch.Act
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Sound

/-!
# Forward-pressure stations

Receives a valid arithmetic packet and a sequence of pitch environments.
Only depends on arithmetic via address and climate. Before winding,
specialization to fixed apertures, or passing to final tape.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Analysis.Langlands

open Physics Pitch Filter

/-- Valid arithmetic packet. -/
structure Seed extends Packet where
  valid : toPacket.Valid

def Seed.setup (P : Seed) : Noise.Setup P.E P.K :=
  ⟨P.σ, P.τ, P.valid.dense, P.valid.has_i⟩

/-- One pitch station for this packet. -/
structure Station (P : Seed) extends Scale where
  g : Geo
  c : Climate g.S
  stamp : g.Addr → ℝ
  code : g.Addr → P.G m

namespace Station

variable {P : Seed} (e : Station P)

structure Fit : Prop where
  sound : e.g.F.Sound
  nesting : e.g.Nesting
  valid : e.c.Valid
  good : ∀ p ∈ P.sig.good, e.g.K.good p
  ok (a) : Packet.ok e.m (e.stamp a)
  stamp (z : e.g.K.Z) : Packet.ok e.m z.1.toAdd →
    |e.stamp (e.g.C.tag z) - z.1.toAdd| ≤ e.M⁻¹
  code {p} : p ∈ P.sig.good → ∀ (z : e.g.K.Z) (k : e.g.K.G), Packet.ok e.m z.1.toAdd →
    ∃ φ, IsConj (P.step e.m p) φ ∧ ∀ j : ℤ,
      Packet.ok e.m (step e.g.K p k z j).1.toAdd →
      e.code (e.g.C.tag (step e.g.K p k z j)) = e.code (e.g.C.tag z) * φ ^ j

/-- Defeq the scale's k, written with Packet.k so word types agree. -/
abbrev k := Packet.k e.m

abbrev W := P.W e.m
abbrev hidden := GroupLab e.W P.ι
abbrev wire := WordLab e.W
abbrev gateState := EN.State e.c.G e.wire

/-- Address rows. -/
def row (b : Ori) (a : e.g.Addr) : P.ι → e.W :=
  P.raw e.m b (e.stamp a) (e.code a)

abbrev palette := Noise.palette P.setup e.k (P.D e.m)

def scalar (j : ℕ) (t : ℝ) : e.gateState :=
  e.palette.scalar e.c.G j t

/-- Active input state on this station's board. -/
structure State where
  A : Alphabet
  p : Port e.hidden A
  y : e.g.F.board.Flag A

instance : Nonempty e.State := ⟨⟨_, .refl e.hidden, 0⟩⟩

def State.term {e : Station P} (y : e.State) (b : Ori) (d : Side) (x : e.gateState) (B : Box) :=
  ask e.c y.p b (e.g.stage y.y (e.g.box d B)) x (e.row b)

end Station

/-- A station at huge scale. -/
structure Farm (P : Seed) {I : Type} (U : UFrame I) where
  node : I → Station P
  huge : Huge (U.cls fun i => (node i).M)

namespace Farm

variable {P : Seed} {I : Type} {U : UFrame I} (f : Farm P U)

instance : CoeFun (Farm P U) (fun _ => I → Station P) := ⟨node⟩

abbrev s : Frame U := ⟨fun i => (f i).toScale, f.huge⟩

abbrev geo : I → Geo := fun i => (f i).g

structure Fit : Prop where
  often : ∀ᶠ i in U.f, (f i).Fit
  budget : f.s.Budget f.geo

abbrev State := ∀ i, (f i).State

end Farm

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

/-!
## Pressure targets

Growth-invariant state from repeated projection. First low/high prices on tiny
panels. Then auxiliary lenses return these bounds to medium slots, in a form
about *increments*. We also need an absolute low price bound for use in
plateau selection.
-/


namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E

open Pitch Filter

/-- Nominal temperature change weaker by `t`. -/
def dial : Ori → ℝ → ℝ
  | .low => id
  | .high => Neg.neg

def level : Ori → ℕ
  | .low => 2
  | .high => 0

variable {I : Type} {U : UFrame I}

/-- Eventual upper bound plus an infinitesimal. -/
def AtMost (U : UFrame I) (v : I → ℝ) (x : ℝ) :=
  ∀ r : ℝ, x < r → ∀ᶠ i in U.f, v i ≤ r

namespace Farm

variable {P : Seed} (f : Farm P U)

def Ground (y : f.State) :=
  f.s.Grounded f.geo (fun i => (y i).y)

/-- Test on medium box. -/
def mid (y : f.State) (B : I → Box) (b : Ori) (t : ℝ) (i : I) :=
  (y i).term b .low ((f i).scalar (level b) (dial b t)) (B i)

structure Pulsed (y : f.State) : Prop where
  ground : f.Ground y
  low {B : I → Box} (hb : f.s.Low B) {j : ℕ} (hj : j = 1 ∨ j = 2) {t : ℝ} (ht : 0 ≤ t) :
    AtMost U (fun i => (y i).term .low .low ((f i).scalar j t) (B i))
      (Real.exp (-2*t) / 2)
  high {B : I → Box} (hb : f.s.High B) {t : ℝ} (ht : 0 ≤ t) :
    AtMost U (fun i => (y i).term .high .high ((f i).scalar 0 (-t)) (B i))
      (Real.exp (-2*t) / 2)

def Medium (B : I → Box) : Prop :=
  f.s.Mid B ∧ (∀ᶠ i in U.f, (f i).d ≤ (B i).band.len)

structure Tuned (y : f.State) : Prop where
  ground : f.Ground y
  probe {B} (hb : f.Medium B) (b : Ori) {t u : ℝ} (ht : 0 < t) (hu : t ≤ u) :
    AtMost U (fun i => f.mid y B b t i - f.mid y B b u i)
      (Real.exp (-2*t) / 2)
  absolute {B} (hb : f.Medium B) :
    ∀ᶠ i in U.f, f.mid y B .low 0 i ≤ (f i).M ^ 57

end Farm

class Excitation : Prop where
  get {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} :
    f.Fit → ∃ y, f.Pulsed y

class Pressure : Prop where
  get {P : Seed} {I : Type} {U : UFrame I} {f : Farm P U} :
    f.Fit → ∃ y, f.Tuned y

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.E
