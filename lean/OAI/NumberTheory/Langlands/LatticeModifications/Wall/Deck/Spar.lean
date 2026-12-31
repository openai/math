module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck

/-!
# A span recording a level of actor

Useful to track readings across change of frame even in an ultraproduct
followed by coarsened specialization.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
open AG Space _root_.CategoryTheory Shape

variable {R : Roster} {S : Shape R} {O : Layer S} {σ : Type}

/-- Span with actors and finiteness. We do not require the actors to fit
an input except on the special fiber. -/
structure Spar (Y : Deck O σ) extends Y.Span where
  charted : Charted space
  actor {A} : space A → S.Actor O.level A
  natural {A B} (f : A ⟶ B) (w : space A) :
    actor (space.map f w) = Actor.map f (actor w)
  special {A} (w : pb src Y.spIncl A) :
    (arr.app w).actor = actor w.val.1


variable {Y : Deck O σ} (P : Y.Spar)

/-- Witnessing a pair of readings with known actor. -/
def Spar.Connects {A} (x y : Y.space A) (a : S.Actor O.level A) : Prop :=
  ∃ w, P.src.app w = x ∧ P.tgt.app w = y ∧ P.actor w = a

variable {P}

lemma Spar.Connects.map {A B} {x y : Y.space A} {a}
    (h : P.Connects x y a) (f : A ⟶ B) :
    P.Connects (Y.space.map f x) (Y.space.map f y) (Actor.map f a) := by
  obtain ⟨w,rfl,rfl,rfl⟩ := h
  exact ⟨P.space.map f w, P.src.naturality .., P.tgt.naturality .., P.natural ..⟩

lemma Spar.Connects.arr {A} {x : Y.special.space A} {y a}
    (h : P.Connects (Y.spIncl.app x) y a) :
    ∃ hx, Y.spIncl.app (Y.special.act.act a x hx) = y := by
  obtain ⟨w,e,rfl,rfl⟩ := h
  let u : pb P.src Y.spIncl A := ⟨(w,x),e⟩
  have hs : (P.arr.app u).src = x := congrArg (·.app u) P.arr_src
  have ha : (P.arr.app u).actor = P.actor w := P.special u
  have fits : (P.actor w).Fits (Y.special.input.app x) :=
    hs ▸ ha ▸ (P.arr.app u).fits
  exact ⟨fits, (congrArg Y.spIncl.app (Y.special.act.act_congr ha.symm hs.symm)).trans
    (congrArg (·.app u) P.arr_tgt)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Deck
