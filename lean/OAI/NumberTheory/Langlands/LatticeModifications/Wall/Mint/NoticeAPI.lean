module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Node.Paint
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.City.Site
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint.Haven
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Counter.Battalion.Fades

/-! # From EO relations directly to measurement vanishing -/

@[expose] public noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
open AG Space Counter Battalion

universe v

namespace City.Site

variable {R : Roster} {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
    {T : Node.Tower R.k A} {C : City.{v} S σ T} [C.Flourishes] (i : C.Site)
    [ChowBM R.k] [Biv (Space R.k)] [Orientation R.k] [ChowCharge R.k]

structure Noticed : Prop where
  paint {z : i.Q.Pixel} {X : Node R.k} (cal : EO.Calibrated X.gd X.cap)
    {U j ι} {L : ι → _} {P}
    (e : X.Paint U j 0 L P)
    (u : (i.spot z).Map X) (inside : ∀ y, ptMap u.f y ∈ U)
    {x : ι → _} (meas : ∀ l, EPicR.cls ((L l).pull u.map) = i.Q.value z (x l)) :
    Fades i z.set (MvPolynomial.aeval (fun l => i.Q.desk.deriv (x l)) P)

  imprint {z : i.Q.Pixel} {X : Node R.k} (cal : EO.Calibrated X.gd X.cap)
    {U j d ι} {L : ι → _} {P}
    (e : X.Print U j 0 d L P)
    (u : (i.spot z).Map X) (inside : ∀ y, ptMap u.f y ∈ U)
    {x : ι → _} (meas : ∀ l, EPicR.cls ((L l).pull u.map) = i.Q.value z (x l))
    {v} (factor : -EPicR.cls (d.L.pull u.map) = i.Q.value z v) :
    Fades i z.set (MvPolynomial.aeval (fun l => i.Q.desk.deriv (x l)) P * i.Q.desk.deriv v)

end City.Site

class NoticeAPI (R : Roster) [ChowBM R.k] [Biv (Space R.k)]
    [ChowCharge R.k] [Orientation R.k] : Prop where
  noticed {S : Shape R} {σ : Type} [Finite σ] {A : Type} [Preorder A]
      {T : Node.Tower R.k A}
      {C : City.{v} S σ T} [C.Wealthy]
      (i : C.Site) : i.Noticed

alias City.Site.noticed := NoticeAPI.noticed

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Mint
