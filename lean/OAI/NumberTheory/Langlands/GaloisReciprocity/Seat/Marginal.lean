module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Seat.LensRead
public import OAI.NumberTheory.Langlands.Arc

/-!
# Lens and pane properties

After peeling (P8 §72.4).
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Seat

open ArithmeticIntersections _root_.MeasureTheory

variable {R : Arith} {K : Sky} (S : Seat R K)

/-- Exact lens-length formula (`thm:threshold-X-Lens`).
Used for reads with a stability condition under peeling. -/
def Marginal (C : R.Bundle) (F : Profile K.G) (x : S.Ink C) : Prop :=
  ∀ {p j G} (_ : p ∈ S.m.retained) (_ : Twin K p j F G)
      {w} (_ : F.mass + G.mass < w)
      {a b} {e : S.P.Eval p} (_ : S.Tall p j e F G (b-a)),
    e.elength (S.sp C w p a b (x w) ⊓ S.aper C w p a b G) =
      S.contact p j e (S.occ C F x) G

structure PaneLaw : Prop where
  /-- A pane realizes each orbital mask. -/
  spec (C) {w p M} {F : Profile K.G} (hp : p ∈ S.m.retained) (h : S.Orbital p M)
      (hw : F.mass ≤ w) (a b) (e : S.P.Eval p) (he : MeasurableSet (M e)) :
    e.eeq (S.pane C w p a b F M) (S.aper C w p a b (F.restrict he))
  zoned (C) {w p} {F : Profile K.G} (hp : p ∈ S.m.retained) (hw : F.mass ≤ w)
      (a b) {X} (hx : S.Split C F w X) :
    S.Zoned C w p a b F (S.sp C w p a b X)

/-- Adding a common profile does not change the comparison of apertures. -/
def Cancel : Prop :=
  ∀ C {w p} (F G H : Profile K.G) (_ : p ∈ S.m.retained)
    (_ : (F ⊔ G).mass + H.mass ≤ w) (a b) (e : S.P.Eval p),
    e.ele (S.aper C w p a b (F+H)) (S.aper C w p a b (G+H)) ↔
    e.ele (S.aper C w p a b F) (S.aper C w p a b G)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Seat
