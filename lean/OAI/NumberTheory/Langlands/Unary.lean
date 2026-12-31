module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Axes.Face
import OAI.NumberTheory.Langlands.FundamentalCurve.Scores.PlayBasic

/-!
# One-axis readings

The setup used already for Paper 2. No products or jet detector required.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open FundamentalCurve Shadow Pairing

namespace FundamentalCurve.Shadow.Model

universe u

variable {k W W' : Type u} [CommRing k] {P : Pool W} (d : Model k P)

/-- Relabel wires. -/
@[implicit_reducible]
def relabel (e : W ≃ W') : Model k (P.relabel e) :=
  { d with
    move := fun p => d.move ((P.relabelMove e).symm p)
    move_mem := fun p => d.move_mem ((P.relabelMove e).symm p)
    move_congr := fun {_ _ p q} => d.move_congr
      (p := (P.relabelMove e).symm p) (q := (P.relabelMove e).symm q)
    move_one := d.move_one
    move_mul := fun p q => d.move_mul ((P.relabelMove e).symm p) ((P.relabelMove e).symm q) }

theorem relabel_refl : d.relabel (.refl _) = d := rfl

end FundamentalCurve.Shadow.Model

namespace HeckeLFunctions.Axes

variable {k : Type} [Field k] (K : Kit k)
variable (W : Wires K.arena k) (e : K.g.Wire ≃ W.Live)
  (F : W.Frame (K.g.model.relabel e))

/-- Axis on the unary chart. In practice `e` is `.refl _`. -/
@[implicit_reducible]
def unary : Axes K 1 where
  G := K.G
  A := K.arena
  W := W
  e := e
  d := K.g.model.relabel e
  F := F
  s := K.s
  read := atPose K 1
  axis _ := id

/-- Trivial realizing sequence. -/
def unaryFace (i) : (unary K W e F).Face i where
  l := pure 0
  z _ := 1
  here := .of_forall fun _ => rfl
  bound := ⟨_,.of_forall fun _ => le_rfl⟩
  escape _ _ := .of_forall fun _ _ _ h => (h (Subsingleton.elim ..)).elim
  rank _ := tendsto_const_nhds

variable {K W e F}

private theorem play (v : K.Valid) :
    Scores.Play (K.g.model.relabel e) K.s := by
  let := v.play
  exact
    { v.play with
      pres_move := fun _ => K.s.pres_move _ }

theorem unary_law (v : K.Valid)
    (hW : W.Laws) (hF : F.Good K.s)
    (hr : (K.s.meter k).Regular)
    (hc : (K.s.meter k).Carries K.s.height) :
    (unary K W e F).Law where
  laws := hW
  good := hF
  play := play v
  regular := hr
  carries := hc
  rat x := (strict v _ x).rat
  supp hx := (K.g.stage _).valid hx 1
  move _ _ := rfl
  unit C _ h := h 1 fun _ _ h => (h (Subsingleton.elim ..)).elim
  unary i _ _ ha h := by
    let := v.play
    exact (h 1).trans (K.s.tr_one ha.rat)
  axis_rat _ := id
  axis_height _ _ _ := rfl
  axis_rank _ _ _ := rfl
  axis_supp _ _ _ _ := id
  axis_add _ _ _ _ _ := rfl
  axis_mul _ _ _ _ _ := rfl
  axis_smul _ _ := rfl
  axis_move _ _ _ _ := rfl

end HeckeLFunctions.Axes

end OAI.NumberTheory.Langlands
