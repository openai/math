module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Align.Back
public import OAI.NumberTheory.Langlands.ED.Tile
public import Mathlib.Algebra.Category.CommAlgCat.Basic

/-!
# Tubes and weaving operations
-/

noncomputable section
namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Align

open ArithmeticIntersections FundamentalCurve
open scoped Ac

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {L : T.Level} {ι : Type}
open ED
variable [Division] [Algebra K0 B.k]

@[expose] public section

/-- A framed system over poses on a spool X. -/
structure Tube (ι d : Type) [Fintype d] (X : L.Spool) where
  C : CommAlgCat.{0} B.k
  p : Framed B.k d C
  act : ι → C →ₐ[B.k] X.End
  lat : ι → Width d → Arith.Form X.gen

namespace Tube

variable {d e : Type} [Fintype d] [Fintype e] {X Y Z : L.Spool}
variable (t : Tube ι d X) (u : Tube ι e Y)

structure Works (b : Back L ι) (s : Scalar L.H) : Prop where
  pos : X.Pos
  paints : b.Paints X t.act
  fabric (i) : ∃ (A : Diagram d L.H.B) (g : Gauge A X.h), s.Horizontal A ∧ g.Based ∧
    g.Reads t.p (fun c => KEnd.hom (t.act i c)) ∧ g.lat = t.lat i

/-- Allows motion along any signed path by pivot operators. -/
def Walks : Prop :=
  ∃ r : Framed.Route d t.C, ∀ i, Framed.Follows r X.h (t.act i) (t.lat i)

/-- Padding on the right. -/
structure Pads (v : Tube ι d (X.tensor Z)) (f : t.C →ₐ[B.k] v.C) : Prop where
  pos : Z.Pos
  p : v.p = t.p.map f
  act i c : v.act i (f c) = X.wr Z (t.act i c)
  lat i W : v.lat i W = (t.lat i W).tensor Z.h.form

/-- Product after padding second factor. -/
structure Weave (v : Tube ι (d ⊕ e) (X.tensor (Y.tensor Z)))
    (f : t.C →ₐ[B.k] v.C) (g : u.C →ₐ[B.k] v.C) : Prop where
  pos : Z.Pos
  splits : v.p.Splits (t.p.map f) (u.p.map g)
  left i c : v.act i (f c) = X.wr _ (t.act i c)
  right i c : v.act i (g c) = X.wl _ (Y.wr _ (u.act i c))
  lat i W V : v.lat i (Width.sum W V) = (t.lat i W).tensor ((u.lat i V).tensor Z.h.form)

end Tube

/-- Available operations on tubes. -/
structure Weaving (b : Back L ι) (s : Scalar L.H) : Prop where
  tile {d} [Fintype d] {X : L.Spool} {t : Tube ι d X} :
    t.Works b s → ∀ i, t.p.Tile X.h (t.act i) (t.lat i)
  walks {d} [Fintype d] {X : L.Spool} {t : Tube ι d X} :
    t.Works b s → ∃ (Z : L.Spool) (v : Tube ι d (X.tensor Z)), ∃ f,
      t.Pads v f ∧ v.Works b s ∧ v.Walks
  weave {d e} [Fintype d] [Fintype e] {X Y : L.Spool} {t : Tube ι d X} {u : Tube ι e Y} :
    t.Works b s → u.Works b s → ∃ (Z : L.Spool) (v : Tube ι (d ⊕ e) (X.tensor (Y.tensor Z))),
      ∃ f g, t.Weave u v f g ∧ v.Works b s

end
end OAI.NumberTheory.Langlands.HeckeLFunctions.Align
