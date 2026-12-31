module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight.LowSale
public import OAI.NumberTheory.Langlands.LatticeModifications.Emission.Flash.TotalFlare
public import OAI.NumberTheory.Langlands.LatticeModifications.Cuisine.Core

/-! Lens year contracts -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Freight

open PIT Supply Filter
open scoped Ac

open Cuisine Emission Projector

variable [Serre.Available.{0}] {K : Ac.{0}} [Tensor K] {I J : Type}
variable {x : Lot K I} {y : Lot K J} {b : x.U.Branch y.U}
variable {P : Projector x y b} {u : P.Band}
variable {p q : Batch x.M.N} {p' q' : Batch y.M.N}



abbrev Wise (x : Lot K I) (p : Batch x.M.N) :=
  (plank x.U x.v.lamp).ok (glow x.v.lamp p)

variable (h : P.Plugged)

local notation "L" => h.flash.left
local notation "R" => Flash.right b y.H
local notation "X" => x.v.lamp
local notation "Y" => y.v.lamp

abbrev bazaar (S : Strip u p p') (a : Wise x p) :
    IsoA (L (meal x.U X p)) (R (meal y.U Y p')) :=
  (S.place h).total a

variable {S : Strip u p p'} {T : Strip u q q'}
variable {f : Tape x.M p q} {g : Tape y.M p' q'} {v : Tape y.M p' p'}

theorem bazaar_trade (a : Wise x p) (d : Wise x q)
    (z : S.Trades T f.mx g.mx) :
    (L).map (mealMap x.U X f) ≫ₐ (bazaar h T d).hom =
      (bazaar h S a).hom ≫ₐ (R).map (mealMap y.U Y g) :=
  (z.rel h).total a d

theorem bazaar_sail (a : Wise x p) (d : Wise x q)
    (z : (S.place h).Sail (T.place h) (x.v.map f.mx) (y.v.map v.mx) (y.v.map g.mx)) :
    ((R).map (mealMap y.U Y v)).IsIso ∧
      (R).map (mealMap y.U Y v) ≫ₐ (bazaar h S a).inv ≫ₐ
      (L).map (mealMap x.U X f) ≫ₐ (bazaar h T d).hom =
        (R).map (mealMap y.U Y g) :=
  z.total a d

theorem bazaar_toll (a : Wise x p) (d : Wise x q)
    (z : S.Tolls T f.mx v.mx g.mx) :
    ((R).map (mealMap y.U Y v)).IsIso ∧
      (R).map (mealMap y.U Y v) ≫ₐ (bazaar h S a).inv ≫ₐ
      (L).map (mealMap x.U X f) ≫ₐ (bazaar h T d).hom =
        (R).map (mealMap y.U Y g) :=
  bazaar_sail h a d (z.sail h)

variable {r : Batch x.M.N} {r' : Batch y.M.N}

theorem static_toll (d : Bool) (z : S.Tolls T f.mx v.mx g.mx) (E : Strip u r r') :
    (jointStrip d S E).Tolls (jointStrip d T E)
      (static d f r).mx (static d v r').mx (static d g r').mx := by
  cases d
  · exact z.wr E
  · exact z.wl E

theorem dyn_toll (d : Bool) (E : Strip u r r') (z : S.Tolls T f.mx v.mx g.mx) :
    (jointStrip d E S).Tolls (jointStrip d E T)
      (dyn d r f).mx (dyn d r' v).mx (dyn d r' g).mx := by
  cases d
  · exact z.wl E
  · exact z.wr E

theorem static_trade (d : Bool) (z : S.Trades T f.mx g.mx) (E : Strip u r r') :
    (jointStrip d S E).Trades (jointStrip d T E)
      (static d f r).mx (static d g r').mx := by
  cases d
  · exact z.wr E
  · exact z.wl E

theorem dyn_trade (d : Bool) (E : Strip u r r') (z : S.Trades T f.mx g.mx) :
    (jointStrip d E S).Trades (jointStrip d E T)
      (dyn d r f).mx (dyn d r' g).mx := by
  cases d
  · exact z.wl E
  · exact z.wr E

