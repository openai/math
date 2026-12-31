module

public import OAI.NumberTheory.Langlands.LatticeModifications.Screening
public import OAI.NumberTheory.Langlands.LatticeModifications.Correct
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Coherent
public import OAI.NumberTheory.Langlands.LatticeModifications.Encore.Tremolo

/-! # Encore API

Coherent action and fresh comparison on the venue (seed anchors).
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Encore
open PIT DG Filter
open scoped Ac

set_option backward.isDefEq.lazyProjDelta false

variable {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    (q : F.Prompt L m A) (e : Performance (F.venue L m).C A)
    (k : q.Cue e.action)

abbrev Pack (a b) := F.room.Region → IsoA (q.c.F a) (q.c.F b)

variable {q} {a b : A}

/-- Fresh charges for the comparison. -/
def Fresh (w : Pack q a b) : Prop :=
  ∀ᶠ r in F.room.tails,
    q.c.vault.holds (F.base \ r) (w r).hom ∧ q.c.vault.holds (F.base \ r) (w r).inv

/-- Battery comparison, including diagram criterion and seed anchors. -/
structure Vibrates (w : Pack q a b) (u : F.room.Region → Tie e a b) :
    Prop extends Tremolo e a b F.room.tails u where
  fresh : Fresh w
  seed (x) : ∀ᶠ r in F.room.tails, k.Sees x (w r).hom (u r _).hom

/-- Credible battery account and coherence. -/
structure Heard : Prop where
  plays : k.Plays
  coherent : Coherent e
  smaller {B : Ac.{0}} [Tensor B] (t : TFun B A) : Coherent (e.restrict t)
  countable : CountableInterFilter F.room.tails
  supply {x y} : q.c.rank x = q.c.rank y → ∃ w : Pack q x y, Fresh w
  play {x y} (w : Pack q x y) : Fresh w → ∃ u, Vibrates e k w u

class API : Prop where
  heard {I D ι : Type} [AddCommGroup D] {M : Machine I}
    [Serre.Available.{0}] {A : Ac.{0}} [Tensor A]
    {F : Folio M D ι} {L : Lab ι} {m : Seal.Mode}
    {q : F.Prompt L m A} (e : Performance (F.venue L m).C A)
    (k : q.Cue e.action) {n} :
    F.U.CI → F.studio.Valid L n → k.Plays → k.Jitter →
    (F.venue L m).Revel q.c.rank e → Heard e k

end OAI.NumberTheory.Langlands.LatticeModifications.Encore
