module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Tower.Bundle
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Predict

/-! # Report: computing with vouchers on pieces (interface) -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Space _root_.CategoryTheory Counter

universe v

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
  {T : Node.Tower R.k A}

namespace City

variable (C : City.{v} S σ T) [C.Flourishes]

abbrev Predict {a} (i : C.cells a) := Battalion.Predict (B := C.battalion) ⟨a,i⟩

structure Forecast [ChowBM R.k] [Biv (Space R.k)] [ChowCharge R.k] [Orientation R.k]
    {a} (i : C.cells a) (s : C.Script i) (j : ℕ) (α : (T.obj a).E) : Prop where
  blank {z : (C.q i).Pixel} (hz : Disjoint z.set (C.win i).view.cap) :
    C.Predict i s z.set 0
  paint {D : Node.Tower R.k A} (t : D.Warm) {f} (b : D.Bundle T f)
    {U ι} {L : ι → _} {P}
    (e : (D.obj a).Paint U j ((f a).pull α) L P)
    {z : (C.q i).Pixel} {u} (r : GD.Map z.gd (D.obj a).gd u)
    (link : Nonempty (GD.Transform (r.trans (f a).map) (z.map.trans (C.win i).map)))
    (inside : ∀ y, ptMap u y ∈ U)
    {x : ι → _} (meas : ∀ l, EPicR.cls ((L l).pull r) = (C.q i).value z (x l)) :
    C.Predict i s z.set (MvPolynomial.aeval (fun l => (C.q i).desk.deriv (x l)) P)
  run {D : Node.Tower R.k A} (t : D.Warm) {f} (b : D.Bundle T f)
    {U ι d} {L : ι → _} {P}
    (e : (D.obj a).Print U j ((f a).pull α) d L P)
    {z : (C.q i).Pixel} {u} (r : GD.Map z.gd (D.obj a).gd u)
    (link : Nonempty (GD.Transform (r.trans (f a).map) (z.map.trans (C.win i).map)))
    (inside : ∀ y, ptMap u y ∈ U)
    {x : ι → _} (meas : ∀ l, EPicR.cls ((L l).pull r) = (C.q i).value z (x l))
    {v} (factor : -EPicR.cls (d.L.pull r) = (C.q i).value z v) :
    C.Predict i s z.set
      (MvPolynomial.aeval (fun l => (C.q i).desk.deriv (x l)) P * (C.q i).desk.deriv v)

end City

class ReportAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    [ChowCharge R.k] [Orientation R.k] : Prop where
  forecast {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
      {T : Node.Tower R.k A}
      (C : City.{v} S σ T) [C.Wealthy]
      {a} {i : C.cells a} {s j α} (h : C.Voucher i s j α) :
    C.Forecast i s j α

alias City.forecast := ReportAPI.forecast

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
