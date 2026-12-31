module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Side.Form
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Surface.Install
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Mount
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Regs.Weave

/-!
# Side decks

P8 §§70–73 (also used in P7). The arithmetic reads of every slot predicate,
on a fixed side. In `.low` these are on the slot indexed by the same profile
and in `.high` on the slot indexed by the dual profile. In both cases
the read is a family of cuts coherent under radial projection at widths
strictly broader than the arithmetic slot, canonically extended by bottom.
This API doesn’t assert any compatibility with pressure or peeling.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity

open ArithmeticIntersections OrderDual
variable {R : Arith} {K : Sky} {S : Static}

/-- Apply a gate (possibly after extension by a fresh factor) to an ink. -/
def Seat.lace (k : Seat R K) (b : MountOp S R)
    {A B : Alphabet} (p : Port A B) (x : k.Ink (b.r.tile A)) : k.Ink (b.r.tile B) :=
  fun w ↦ toDual (b.r.weave (k.t.T w) p (x w).ofDual)

/-- Arithmetic reads. -/
structure SideDeck (k : Seat R K) (b : MountOp S R) (F : Surface K S) (s : Side) where
  read {X : Shape K} {A : Alphabet} : (F.slot X).Cut A → k.Ink (b.r.tile A)

abbrev LowDeck (k : Seat R K) (b : MountOp S R) (F : Surface K S) :=
  SideDeck k b F .low

/-- Both sides. -/
abbrev Deck (k : Seat R K) (b : MountOp S R) (F : Surface K S) :=
  ∀ s, SideDeck k b F s

variable {k : Seat R K} {b : MountOp S R} {F : Surface K S} {s : Side}

namespace SideDeck

open _root_.MeasureTheory

/-- Laws on reads: lattice and port compatibility; matching lengths and heights.
No condition on the side of `X`. -/
structure Good (D : SideDeck k b F s) : Prop where
  regular {X : Shape K} (h : X.Regular) : K.Regular (s.form X.thick)
  normal {X A} (x : (F.slot X).Cut A) :
    k.Normal (b.r.tile A) (s.form X.thick) (D.read x)
  read_bot {X A} : D.read (⊥ : (F.slot X).Cut A) = ⊥
  read_top {X : Shape K} {A w} (hw : (s.form X.thick).mass < w) :
    D.read (⊤ : (F.slot X).Cut A) w = k.slot (b.r.tile A) w (s.form X.thick)
  read_inf {X A} (x y : (F.slot X).Cut A) :
    D.read (x ⊓ y) = D.read x ⊓ D.read y
  read_sup {X A} (x y : (F.slot X).Cut A) :
    D.read (x ⊔ y) = D.read x ⊔ D.read y
  read_st {X : Shape K} {w} (hw : (s.form X.thick).mass < w) {A} (x : S.Cut A) :
    D.read ((F.slot X).st x) w =
      k.draw (b.r.tile A) (s.form X.thick) (toDual (b.trait x)) w
  read_push {X A B} (p : Port A B) (x : (F.slot X).Cut A) :
    D.read ((F.slot X).push p x) = k.lace b p (D.read x)
  read_into {Y X : Shape K} (h : Y.Starts X) {w} (hw : (s.form X.thick).mass < w)
      {A} (y : (F.slot Y).Cut A) :
    D.read (F.into h y) w = D.read y w
  occ_read {X A} (x : (F.slot X).Cut A) :
    k.occ (b.r.tile A) (s.form X.thick) (D.read x) =ᵐ[K.κ] s.form (F.occ x)
  xi_read {X : Shape K} (h : X.Regular) {A} (x : (F.slot X).Cut A) :
    k.xi (b.r.tile A) (s.form X.thick) (D.read x) = F.xi x
  rk_read {X : Shape K} {w} (hw : (s.form X.thick).mass < w)
      {A} (x : (F.slot X).Cut A) :
    rk (D.read x w) = s.mass (F.occ x)
  ht_read {X : Shape K} (h : X.Regular) {w} (hw : (s.form X.thick).mass < w)
      {A} (x : (F.slot X).Cut A) :
    k.ht (b.r.tile A) w (D.read x w) = F.xi x + ↑(w * s.flip.mass (F.occ x) : ℝ)

@[instance_reducible] def install (D : SideDeck k b F s) (l : F.Lenses) :
    SideDeck k b (F.install l) s := ⟨D.read⟩

theorem Good.install {D : SideDeck k b F s} (h : D.Good) (l : F.Lenses) :
    (D.install l).Good :=
  { h with }

end SideDeck

namespace Deck

def Good (D : Deck k b F) : Prop := ∀ s, (D s).Good

@[instance_reducible] def install (D : Deck k b F) (l : F.Lenses) : Deck k b (F.install l) :=
  fun s ↦ (D s).install l

theorem Good.install {D : Deck k b F} (h : D.Good) (l : F.Lenses) :
    (D.install l).Good :=
  fun s ↦ (h s).install l

end Deck
end OAI.NumberTheory.Langlands.GaloisReciprocity
