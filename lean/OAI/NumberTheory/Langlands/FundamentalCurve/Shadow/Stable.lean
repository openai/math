module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Shadow.Pool.Word

/-!
# Compatibility with tensor rearrangement

We isolate the extra stability laws of a frame relevant to
compression and rectangular substitution, without exposing the full
coherence machinery.
-/

@[expose] public section


namespace OAI.NumberTheory.Langlands.FundamentalCurve.Shadow
open scoped Ac

variable {k V : Type} [CommRing k] {P : Pool V} {C : Ac.{0}} [Tensor C]

noncomputable abbrev Pool.Word.objAt (u : P.Word) (label : V → C) := u.ctx.eval label

/-- Presentation, like Wires.Frame but in a plain tensor category. -/
structure Screen (label : V → C) (d : Model k P) where
  put : (u : P.Word) → Mor (u.objAt label) (u.objAt label) → d.R

namespace Screen

variable {label : V → C} {d : Model k P}

/-- Rearrangements of the same row positions. -/
inductive Reorder : (u v : P.Word) → IsoA (u.objAt label) (v.objAt label) → Prop
  | refl (u) : Reorder u u (.refl _)
  | symm {u v e} : Reorder u v e → Reorder v u e.symm
  | trans {u v w e g} : Reorder u v e → Reorder v w g → Reorder u w (e.trans g)
  | pair {u v u' v' e g} (a b) : Reorder u v e → Reorder u' v' g →
      Reorder (u.pair u' a) (v.pair v' b) (e.tensor g)
  | assoc (u v w : P.Word) (a b c d) :
      Reorder ((u.pair v a).pair w b) (u.pair (v.pair w c) d) (tAssoc (u.objAt label) (v.objAt label) (w.objAt label))
  | braid (u v : P.Word) (a b) :
      Reorder (u.pair v a) (v.pair u b) (tBraid (u.objAt label) (v.objAt label))
  | left (u : P.Word) (a) : Reorder (P.emptyWord.pair u a) u (tLUnit (u.objAt label))
  | right (u : P.Word) (a) : Reorder (u.pair P.emptyWord a) u (tRUnit (u.objAt label))


/-- Implement a word enlargement by a tensor complement. -/
def Implements (F : Screen label d) (u v : P.Word) (Y : C)
    (e : IsoA ((u.objAt label) ⊗ₒ Y) (v.objAt label)) : Prop :=
  ∀ x, F.put v (e.inv ≫ₐ x ▷ₐ Y ≫ₐ e.hom) = F.put u x

/-- Stable in spectator context. -/
def StableImplements (F : Screen label d) (u v : P.Word) (Y : C)
    (e : IsoA ((u.objAt label) ⊗ₒ Y) (v.objAt label)) : Prop :=
  F.Implements u v Y e ∧
  ∀ (w : P.Word) (a b), F.Implements (w.pair u a) (w.pair v b) Y
    ((tAssoc (w.objAt label) (u.objAt label) Y).trans ((IsoA.refl _).tensor e))

structure Stable (F : Screen label d) : Prop where
  inj (u) : Function.Injective (F.put u)
  mem (u f) : F.put u f ∈ d.onWord u.rows
  exists_put (u : P.Word) {x} : x ∈ d.onWord u.rows → ∃ f, F.put u f = x
  aid (u : P.Word) : F.put u (aid (u.objAt label)) = 1
  add (u f g) : F.put u (f + g) = F.put u f + F.put u g
  seq (u f g) : F.put u (f ≫ₐ g) = F.put u g * F.put u f
  pair (u v : P.Word) (h) (f : Mor (u.objAt label) (u.objAt label)) (g : Mor (v.objAt label) (v.objAt label)) :
    F.put (u.pair v h) (f ⊗ₐ g) = F.put u f * F.put v g
  move (u : P.Word) (p) (f : Mor (u.objAt label) (u.objAt label)) :
    d.move p (F.put u f) = F.put (u.move p) f
  reorder {u v : P.Word} {e : IsoA (u.objAt label) (v.objAt label)} : Reorder u v e →
    ∀ x, F.put v (e.inv ≫ₐ x ≫ₐ e.hom) = F.put u x
  implements {u v : P.Word} : u.rows ⊆ v.rows →
    ∃ (w : P.Word) (a : Disjoint u.rows w.rows) (e : IsoA ((u.objAt label) ⊗ₒ (w.objAt label)) (v.objAt label)),
      Reorder (u.pair w a) v e ∧ F.StableImplements u v (w.objAt label) e
  /-- Rectangular substitution on the first part of the word.
  We don't specify anything off its natural domain. -/
  rect (u v : P.Word) (i : Mor (v.objAt label) (u.objAt label)) (p : Mor (u.objAt label) (v.objAt label)) :
    ∃ g : d.R → d.R, ∀ (w : P.Word) (a b) (x : Mor ((u.objAt label) ⊗ₒ (w.objAt label)) ((u.objAt label) ⊗ₒ (w.objAt label))),
      g (F.put (u.pair w a) x) = F.put (v.pair w b) (i ▷ₐ (w.objAt label) ≫ₐ x ≫ₐ p ▷ₐ (w.objAt label))

