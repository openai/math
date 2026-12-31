module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.CrossRead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Matchmaker
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Bakery
public import OAI.NumberTheory.Langlands.Base.Coherent

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.GaloisReciprocity

namespace Stem
open ArithmeticIntersections Arith Mixed FundamentalCurve Winding _root_.OAI.NumberTheory.Langlands.GaloisReciprocity.Stem.Valuation

/-!
# Wires at Artin stages and assembly

We will need two kinds of matching.

* Price on an arbitrary finite Galois label group. Only uses
wire validity (the phase action condition) and epoch wire comparison.

* Integral matching with a spindle for zonal slots. Different mechanism:
the Atlas was constructed on an amplification of that very spindle.

Here we combine these inputs for the matchmaker. For the bakery we need
integral matching and wires, but not the same-price condition: the
winding estimate applies directly to every good wire.
-/

namespace Forge

open ArithmeticGeometry.Langlands

/-- The return wire along any Artin projection is good. -/
def Blaze : Prop :=
  ∀ {E B : Base} [E.Valid] [B.Valid] {r : Reversal E.R B.R}, E.Dual B r →
  ∀ {T : Tower B} [T.Valid] [SecondCountableTopology T.K]
    (A : T.Atlas) [A.Valid] [A.Unit]
    (c : Backdrop T) {F : GField} (π : c.sky.G →ₜ* F.G),
    (∀ x, π (c.q.proj x) = GalCompact.artin T.K F x) →
    ∀ w, 0 < w → GoodWire E F (back r (c.seat A) π w) w

theorem epi {B : Base} {T : Tower B} {c : Backdrop T} {F : GField}
    {π : c.sky.G →ₜ* F.G} (h : ∀ x, π (c.q.proj x) = GalCompact.artin T.K F x) :
    Function.Surjective π := by
  intro y
  obtain ⟨x, rfl⟩ := GalCompact.artin_surjective T.K F y
  exact ⟨_, h x⟩

theorem rank {B : Base} {T : Tower B} (A : T.Atlas) [A.Valid] [A.Unit]
    (c : Backdrop T) (w) (hw : 0 < w) :
    ((c.seat A).t.T w).rank = w := by
  change (A.tape.T w).rank = _
  rw [A.tapeValid.rank hw.le, A.mult, one_mul]

/-- Supply matching axles without committing to prices. -/
def Lined : Prop :=
  ∀ {B : Base} (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (d : DualSpindle B), d.Good → ∃ A, Ready T A d.E

theorem matchmaker (blaze : Blaze) (lined : Lined)
    (spun : ∀ (E : Base) [E.Valid] (s : Spindle E.R), s.Valid E.pal Set.univ 1 →
      ∀ F w, 0 < w → GoodWire E F (forward s F w) w)
    (wm : ∀ (E : Base) [E.Valid], WireMatch E) :
    Matchmaker := by
  constructor
  intro B T _ _ d hd
  obtain ⟨A, hA⟩ := lined T d hd
  refine ⟨A, hA, ?_⟩
  let := hd.primal
  let := hd.emitter
  let := hA.valid
  let := hA.unit
  intro _ _ c F π h
  apply samePrice _ _ _ _ (wm _) (blaze hd.dual A c π h) (spun _ _ hd.spindle F)
  intro w hw
  rw [rank A c w hw]
  simpa using (hd.spindle.shaft.node hw.le).rank.symm

variable [PeriodRings]

/-- Uniform winding input for all coefficients. -/
def Hot (E : Base) [E.Valid] (N : Markers E.R) : Prop :=
  ∀ {ℓ : ℕ} [Fact ℓ.Prime] {ι : Type} [Fintype ι] [DecidableEq ι]
      (ρ : ZpMatRep ℓ (AbsGal ℚ) ι), ρ.barRep.Geometric → ρ.barRep.Effective →
      ∀ G : GField, ∃ c, WindCost E N ρ G c

/-- Producer-side data at an emitter and reversal. -/
def Performance {E B : Base} [E.Valid] (r : Reversal E.R B.R) : Prop :=
  ∃ (S : Static) (C : Climate S) (b : MountOp S B.R) (N : Markers E.R),
    C.Valid ∧ b.Valid ∧ Hot E N ∧ Nonempty (Resonant r b N C.mic)

theorem ripe (blaze : Blaze)
    {u : Stem} (hu : u.Valid)
    [u.E.Valid] {r : Reversal u.E.R u.B.R} (dual : u.E.Dual u.B r)
    (base : Cross.Baseline u.E.R)
    {N : Markers u.E.R} (hot : Hot u.E N) (play : Resonant r u.b N u.C.mic) :
    u.Ripe := by
  let := hu.base
  let := hu.tower
  let := hu.countable
  let := hu.atlas
  let := hu.unit
  constructor
  intro ℓ _ ι _ _ ρ hg he G
  obtain ⟨b, hb⟩ := hot ρ hg he G
  refine ⟨b, hb.pos, ?_⟩
  intro c _ s H π h
  exact resonance base s.deck s.sound.toSlotLaw play (epi h)
    (blaze dual u.A c π h) (rank u.A c) hb

def Performer : Prop :=
  ∀ {E B : Base} [E.Valid] [B.Valid] (r : Reversal E.R B.R), E.Dual B r → Performance r

theorem bakery [GenesisAPI] [Matchmaker] (blaze : Blaze) (perform : Performer)
    (base : ∀ (E : Base) [E.Valid], Cross.Baseline E.R)
    {B : Base} (T : Tower B) [T.Valid] [SecondCountableTopology T.K]
    (d : DualSpindle B) (hd : d.Good) :
    Bakery := by
  let := hd.primal
  let := hd.emitter
  obtain ⟨A,h⟩ := Matchmaker.choose T d hd
  obtain ⟨S,C,b,N,hC,hb,hot,⟨p⟩⟩ := perform d.r hd.dual
  let u : Stem := ⟨B,d.E,T,A,S,C,b⟩
  have valid : u.Valid :=
    ⟨hd.primal, hd.emitter, fun c => h.spools c b, ‹T.Valid›,
     ‹SecondCountableTopology T.K›, h.valid, h.unit, hb, hC⟩
  let : u.E.Valid := hd.emitter
  exact ⟨u, valid.grows (ripe blaze valid hd.dual (base d.E) hot p)⟩

end Forge
end Stem
end OAI.NumberTheory.Langlands.GaloisReciprocity
