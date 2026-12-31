module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.Legation.Hydra
public import OAI.NumberTheory.Langlands.ArithmeticShtukas.Dawnfold.Slip
public import OAI.NumberTheory.Langlands.LatticeModifications.Camp
public import OAI.NumberTheory.Langlands.LatticeModifications.Slot.Tatted

/-!
# A Twilight view and its low sensors
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply _root_.Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}

open ArithmeticShtukas Dawnfold Slot Legation
open scoped Ac
variable [GenericKit.{0}] [VelocityKit.{0}] {B : Backdrop} {X W : WireSys B.N}
variable {I : Type}

/-- Donor and crossings. -/
structure Rower (S : FieldSetup F) (X W : WireSys B.N) where
  o : Outpost B
  l : S.Scope o.p
  turn : X.Emb o.sys
  slip : Slip W o

namespace Rower

variable (r : Rower S X W) (s : Style S) (x : Col → S.clock.Color)

abbrev row : Row S X :=
  ⟨r.o,r.l,fun _ => s.a,r.turn,s.near r.l x⟩

abbrev pool (I : Type) : Pontoon (o := r.o) (l := r.l) (a := s.a) (W := fun _ : I => W) :=
  ⟨fun _ => s.lag r.l x, fun _ => r.slip.sight, fun _ => r.slip.crossing⟩

/-- Static camp-through-the-years on Far. -/
abbrev camp {s : Style S} (h : s.Ready r.l) (I : Type) :
    Camp S (fun _ : I => W) Unit :=
  ⟨r.o,r.l,s.rig _ I,h.nest,(r.pool s x I).far,s.mist r.l x⟩

def Hot : Prop :=
  ∃ R d, Slot.Supply.{0} R r.l s.a ∧ R.admits r.o.vox d ∧
    ∀ {V} (z : W.pred V), Matin d (V := r.o.cast V) (fun k => (r.slip.sight k).sp z)

end Rower


structure View (S : FieldSetup F) (X W : WireSys B.N) where
  style : Style S
  ban : Finset Nat.Primes
  tuner : Tuner
  tie : W.Spec X

namespace View

variable (v : View S X W)

def Repeats : Prop :=
  ∀ {Y Z} {w : W.pred (Y ⊗ₒ Z)}, Swatch w → Tatted (v.tie.sp w)

abbrev Panel (f : Face) :=
  S.Ink → Anchor.Cradle.auxShape S → Speaker S B W f v.tuner

variable (r : Rower S X W) (f : Face) (x : Col → S.clock.Color)

structure Drives : Prop where
  ready : v.style.Ready r.l
  aligns : r.slip.Aligns v.tie r.turn
  hot : r.Hot v.style

structure Sees (L : v.Panel f) : Prop extends v.Drives r where
  clear : v.style.Clear r.o.p f x
  plays :
    let m := (r.pool v.style x Unit).far ()
    ∃ D, ∀ h, S.Writable v.ban h → ∀ A,
      (L h A).Plays m (m.center ready.nest ((v.style.rig r.l Unit).label v.style.maple () h) A) D

def Seen : Prop :=
  ∃ L, v.Sees r f x L

def Morning {D : Type} (rs : D → Rower S X W) (f : Face) (x : Col → S.clock.Color) : Prop :=
  ∃ L, ∀ d, v.Sees (rs d) f x L

end View

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
