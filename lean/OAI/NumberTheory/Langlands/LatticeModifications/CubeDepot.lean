module

public import OAI.NumberTheory.Langlands.LatticeModifications.Palet
public import OAI.NumberTheory.Langlands.WideA.TensorWide

/-!
# The depot for multiplier issuance

A depot is attached to an actor (a bench and an eye). Some cuts are *salable*;
typically this is an empty-support condition. To handle Gauß specialization,
work in a wide subcategory of the passive wires, with morphisms written in *ink*
(that is, specialize).

An ink arrow is *paid* if its range is preserved at all specializations in
question, an essential requirement as specialization can decrease image
length. The depot can cover any salable cut (after a spectator) by a paid
arrow. A *receipt* is the certificate for a multiplier obtained by reading a
rotor through such a cover, before specializing.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications
open scoped Ac

variable {N C : Ac} [Tensor N] [Abel C] [Measured C] {X Y : N}

namespace Palet

variable (G : Palet N C)

/-- Restriction to a wide subcategory. -/
@[instance_reducible]
def sub (W : WideA N) [W.TensorClosed] : Palet W.cat C where
  rank X := G.rank (W.incl X)
  isRank := {
    nonneg X := G.isRank.nonneg (W.incl X)
    iso e := G.isRank.iso (W.incl.iso e)
    bip X Y := G.isRank.bip (W.incl X) (W.incl Y)
    tensor X Y := G.isRank.tensor (W.incl X) (W.incl Y)
  }
  unit_rank := G.unit_rank
  W := G.W
  pos := G.pos
  ev := W.incl.seq G.ev
  len_ev X := G.len_ev (W.incl X)
  wr {X} A Y := G.wr (X := W.incl X) A (W.incl Y)
  sz {X} A Y := G.sz (X := W.incl X) A (W.incl Y)
  sup {X} A A' Y := G.sup (X := W.incl X) A A' (W.incl Y)
  push f A Y := G.push (W.incl.map f) A (W.incl Y)
  post {X} _ _ A g := G.post (X := W.incl X) A (W.incl.map g)
  assoc {X} A Y Z := G.assoc (X := W.incl X) A (W.incl Y) (W.incl Z)

/-- Cylindrical enlargement on a battery cut. -/
def swell {F : N} (S : G.Cut (Y ⊗ₒ F)) (D : N) : G.Cut (Y ⊗ₒ (F ⊗ₒ D)) :=
  G.map (tAssoc ..).hom (G.wr S D)

variable (F : N)

/-- A rotor read through a column. The auxiliary `D` is needed for the shape to
be square (same carrier on source and target). -/
def Reads {P : N} (p : Mor P (Y ⊗ₒ F)) (x : Spigot Y) : Prop :=
  ∃ w : Spigot P, w.Rotor G.rank ∧
    ∃ D, G.rank D = 1 ∧
    ∃ (i : IsoA x.carrier (w.carrier ⊗ₒ D))
      (j : IsoA x.carrier (F ⊗ₒ (w.carrier ⊗ₒ D))),
      x.val ≫ₐ Y ◁ₐ j.hom ≫ₐ (tAssoc ..).inv =
        i.hom ≫ₐ w.val ▷ₐ D ≫ₐ (tAssoc ..).hom ≫ₐ p ▷ₐ (w.carrier ⊗ₒ D)

end Palet

namespace Mirror

variable (G : Palet N C)

/-- Closure properties of salable cuts. -/
structure Shelf where
  sal {X : N} : G.Cut X → Prop
  top (X : N) : sal (⊤ : G.Cut X)
  sup {X : N} {A B : G.Cut X} : sal A → sal B → sal (A ⊔ B)
  bot (X : N) : sal (⊥ : G.Cut X)
  inf {X : N} {A B : G.Cut X} : sal A → sal B → sal (A ⊓ B)
  map {X Y : N} (f : Mor X Y) {A : G.Cut X} : sal A → sal (G.map f A)
  comap {X Y : N} (f : Mor X Y) {B : G.Cut Y} : sal B → sal (G.comap f B)
  wr {X : N} {A : G.Cut X} : sal A → ∀ Y, sal (G.wr A Y)

/-- Policies designating salable cuts and paid columns (in the ink category). -/
structure Shop extends Shelf G where
  paid {X Y : N} : Mor X Y → Prop

/-- A depot at an actor. -/
structure Depot extends Shelf G where
  ink : WideA N
  [closed : ink.TensorClosed]
  paid {X Y : ink.cat} : Mor X Y → Prop

attribute [instance] Depot.closed

variable {G}

namespace Depot
variable (D : Depot G)

abbrev cat := D.ink.cat

abbrev g : Palet D.cat C := G.sub D.ink

def shop : Shop D.g where
  sal {X} A := D.sal (X := D.ink.incl X) A
  top X := D.top (D.ink.incl X)
  sup h h' := D.sup h h'
  bot X := D.bot (D.ink.incl X)
  inf h h' := D.inf h h'
  map f _ h := D.map (D.ink.incl.map f) h
  comap f _ h := D.comap (D.ink.incl.map f) h
  wr h Y := D.wr h (D.ink.incl Y)
  paid := D.paid

end Depot

variable (L : Shop G)

/-- Availability in a depot. -/
structure Shop.Ready : Prop where
  rotors : Spigot.Supply G.rank
  floats {F : N} : G.rank F = 1 → G.Floats F
  covers {X : N} {A : G.Cut X} : L.sal A →
    ∃ F P, G.rank F = 1 ∧ ∃ p : Mor P (X ⊗ₒ F),
      L.paid p ∧ G.map p ⊤ = G.wr A F

abbrev Depot.Ready (D : Depot G) := D.shop.Ready

/-- Receipt for a multiplier. -/
structure Shop.Receipt (F : N) (S : G.Cut (Y ⊗ₒ F)) (x : Spigot Y) : Prop where
  sal : L.sal S
  rank : G.rank F = 1
  voucher :
    (∃ D P, G.rank D = 1 ∧
      ∃ p : Mor P ((Y ⊗ₒ F) ⊗ₒ D), (L.paid p ∨ p.IsIso) ∧
        G.map p ⊤ = G.wr S D ∧
        G.Reads _ (p ≫ₐ (tAssoc ..).hom) x)

/-- An issued probe (in ink), at the given wire. -/
structure Shop.Probe (Y : N) where
  F : N
  S : G.Cut (Y ⊗ₒ F)
  x : Spigot Y
  receipt : L.Receipt F S x

end Mirror
end OAI.NumberTheory.Langlands.LatticeModifications
