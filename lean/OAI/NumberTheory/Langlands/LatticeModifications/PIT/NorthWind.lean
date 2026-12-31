module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Glide
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Kite.KiteMill
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Windlass

/-!
# Horizontal engine key

A stationary horizontal engine. Gates of internal induction.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Supply
open scoped Ac

variable {I : Type} {M : Machine I}

/-- Appendage to carry along for a patch.
Its width is fixed and ordinary; can be zero. It is
before every test marker in speed. -/
structure Billow (s : Station I) (w : Qty) (Z : I → Tokens) : Prop where
  supp : s.F.supports w
  nonneg : 0 ≤ w
  width : ∀ᶠ i in s.U.f, (Z i).width = w
  allowed : Allowed s.U s.K s.F Z
  plain : ∀ᶠ i in s.U.f, (Z i).Plain
  spare : RoleSpare s.U Z
  slow : ∀ᶠ i in s.U.f, ∀ m : Marker, m.slots = s.F.slots →
    m.word ⊆ (s.K i).tokens → s.Gate m →
    (s.K i).Before (Z i) m.word

/-- Appending billows does not stop this tape being neutral. -/
def Tape.Floats (s : Station I) (p : Lamps M)
    {a b} (f : Tape M a b) :=
  ∃ X, RoleSpare s.U X ∧ ∀ w Z, Billow s w Z →
    (∀ᶠ i in s.U.f, Disjoint (X i) (Z i)) →
      (f.wr (.text M Z)).Neutral s p

class Crosswind : Prop where
  fills {I : Type} {M : Machine I} {p : Lamps M} {s : Station I}
      {a b} {f : Tape M a b} {x} {P : Plate p} :
    Aboard s p → Swarm s x a → Swarm s x b → f.Floats s p →
    Squeeze s x x P P → f.Fills s P P

namespace Splice

open CategoryTheory.Langlands

variable (M : Machine I) (i : I) {J : Type} [Fintype J]

variable (Y D : J → Tokens) (k : J → ℕ) (A : Tokens) (X : M.N i)

abbrev chunks : Fidx :=
  .fin (Fintype.card ((j : J) × Fin (k j)))

def number : ((j : J) × Fin (k j)) ≃ chunks k :=
  Fintype.equivFin _

@[instance_reducible]
def pile : Pkt (M.N i) Grade where
  idx := chunks k
  term jk := ⟨deg (Y ((number k).symm jk).1),X⟩

abbrev Paper :=
  Mat (M.R i) (M.bench i).A (pile M i Y k X) (.single ⟨deg A,X⟩)

def Clean (f : Paper M i Y k A X) :=
  ∀ (p : Lamp (M.bench i)) (_ : p.Full) (c : ℝ) (t : Pkt (M.N i) Grade),
    (∀ l,
      let W := word (t.term l)
      deg W = (t.term l).g ∧ Disjoint A W ∧
      Insert.Row p.cost (fun j => (M.book i).mul (W ∪ Y j) (D j) (W ∪ A)) k none c) →
    p.ν (p.eye.map (M.fire i (f.wr t))).ker.obj ≤
      p.unit * c * (M.bench i).rank X * heft M i t

end Splice

open Splice in
class SpliceKit : Prop where
  paper {I : Type} (M : Machine I) (i : I) {J : Type} [Fintype J]
      (Y D : J → Tokens) (k : J → ℕ) (A : Tokens) (X : M.N i)
      (r : (M.bench i).S.Region) :
    Spigot.Supply (M.bench i).rank → (M.bench i).S.Bank r →
    (∀ j, deg (Y j) + deg (D j) = deg A) →
      ∃ f : Paper M i Y k A X, Hands M i r f ∧ Clean M i Y D k A X f

structure NorthWind (s : Station I) (p : Lamps M) (B : Kite.Provider M) : Prop where
  flies : Kite.Flies s p B
  lifts {x} {P : Plate p} : Squeeze s x x P P → Kite.Lifts s B x P
  glide {a b : Batch M.N} {x y m c} {f : Tape M a b} :
    s.F.White x → Moment s a x y m c → Moment s b x y m c → f.Glides s.U →
      f.Neutral s p ∧ ∀ P : Plate p, Squeeze s x x P P → f.Fills s P P
  horizontal : HorizontalLaw s M

def NorthWind.Works (f : Kite.Mill) :=
  ∀ {I} {M : Machine I} {s : Station I} {p : Lamps M},
    Aboard s p → NorthWind s p (f.provider s M)

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
