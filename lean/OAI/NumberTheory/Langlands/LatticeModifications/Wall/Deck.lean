module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WallMeadow
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Valid

/-!
# Total geometry with special-fiber action

The optional vector-space coordinates help in varying a satellite at a
small scale. In this situation there may be no action on the total
space by the ordinary actors, even though these act in the special fiber.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall
open AG Space _root_.CategoryTheory

variable {R : Roster} {S : Shape R}

structure Deck (O : Layer S) (σ : Type) where
  space : Space R.k
  map : space ⟶ O.space
  vec : space ⟶ R.meadow σ
  special : Special O
  spIncl : special.space ⟶ space
  cart : IsPullback spIncl special.map map O.spIncl

variable {O : Layer S} {σ : Type}

namespace Deck

variable (Y : Deck O σ)

def project : Y.space ⟶ prod O.space (R.meadow σ) :=
  prod.lift Y.map Y.vec

def t : Y.space ⟶ R.line :=
  Y.map ≫ O.t

def generic : Set Y.space.Pt := ptMap Y.map ⁻¹' O.generic

structure Valid : Prop where
  layer : O.Valid
  charted : Charted Y.space
  proper : PQPProper Y.project
  iso : IsoAbove Y.project (ptMap (prod.fst ..) ⁻¹' O.generic)
  dense : Dense Y.generic


/-- Algebraic package bounding through-specialization transitions.
May arise from total action arrows, or e.g. a substitute family
of groupoid arrows allowing flex of trait inputs. -/
structure Span where
  space : Space R.k
  src : space ⟶ Y.space
  tgt : space ⟶ Y.space
  time : tgt ≫ Y.t = src ≫ Y.t
  arr : pb src Y.spIncl ⟶ Y.special.gd.arr
  arr_src : arr ≫ Y.special.gd.src = pb.snd _ _
  arr_tgt : arr ≫ Y.special.gd.tgt ≫ Y.spIncl = pb.fst _ _ ≫ tgt

end Deck

def Model.deck {T : Trait S} (M : Model O T) : Deck O Empty where
  space := M.space
  map := M.map
  vec := ⟨fun _ i => i.elim, fun _ _ => funext fun i => i.elim⟩
  special := M.special
  spIncl := M.spIncl
  cart := pb.isPullback M.map O.spIncl

end OAI.NumberTheory.Langlands.LatticeModifications.Wall
