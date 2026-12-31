module

public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Face
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Pose
public import OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane.Reel

/-! Eligibility of elementary movements. -/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane

open _root_.CategoryTheory Supply PIT Emission Cuisine DG Rees Stand

variable {K : Ac.{0}} [Tensor K] {I : Type} {S : Theme I}
    {x : Years K S} {U : UFrame I} {F G : Face} {m : S.Records}
    [Serre.Available.{0}]
    {h : Perch x U F G m} {M : Type} [GeneralizedBooleanAlgebra M]
    (t : Trolley h M)

/-- Year geometry, funding, corner room, and preservation in a fixed packet. -/
structure Spool : Prop where
  cast : h.billX.Cast
  mid {a b : Gilt t} : Shift a b → t.HotX b.s a.x
  funded (a : Gilt t) (q : Tint t) : Funded U (x.lamp m) (t.joint a.s a.x q.val)
  toll {a b : Gilt t} (g : Shift a b) (ha : t.HereY a.s a.x) (hb : t.HereY b.s b.x) :
    ∃ z : h.hedgeY.Arrow (t.landY a.s a.x) (t.landY b.s b.x), z.shoot = g.shot
  slip {v w} (e : h.Edge v w) {p} (hp : t.HotX v p) (kp : t.HotX w p) (q : Tint t) :
    (jointClaim t ⟨v,p,hp⟩ q).Pass (jointClaim t ⟨w,p,kp⟩ q)
      (mealMap U (x.lamp m) (slide t e p q.val))

end OAI.NumberTheory.Langlands.LatticeModifications.Cache.Pane
