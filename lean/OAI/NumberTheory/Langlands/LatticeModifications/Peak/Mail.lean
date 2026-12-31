module

public import OAI.NumberTheory.Langlands.Price.PostageDef
public import OAI.NumberTheory.Langlands.LatticeModifications.Peak.BranchJoint
public import OAI.NumberTheory.Langlands.Price.SeqDefs

/-! API for comparing bills through paths and primary-price identifications. -/

@[expose] public section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Peak

open DG _root_.CategoryTheory

def Knot.Post (k : ℝ) (S : Knot) (x : S.C.Obj) (T : Knot) (y : T.C.Obj) : Prop :=
  ∀ p, ‖S.price.postage S.pay p x - T.price.postage T.pay p y‖ ≤ T.price.allowance k p y

class MailLaw : Prop where
  iso {k S T x y y'} : Knot.Good k T → (y ≅ y') → Knot.Post k S x T y → Knot.Post k S x T y'
  bridge {S V T : Knot} {k : ℝ} {f : S.C ⟶ V.C} {x : S.C.Obj} {y : T.C.Obj}
      {I : Type} {U : UFrame I} [U.CI] {z : I → V.C.Obj} :
    S.Good k → V.Good k → T.Good k → S.Offers V f 1 →
    Knot.Joint U k (fun _ => V) z T y →
    (∀ i (P : Price V.C.triCat) p, P.D p (f.obj x) ≤ P.D p (z i)) →
    Knot.Post k S x T y
  limit {S T : Knot} {k : ℝ} {X Y : Diag seq S.C} {X' Y' : Diag seq T.C}
      {f : X ⟶ Y} {g : X' ⟶ Y'} :
    S.Good k → T.Good k → S.price.SRC f → T.price.SRC g →
    (∀ n, Knot.Post k S (X.ob n) T (X'.ob n)) →
    S.pay (Y.ob 0) = T.pay (Y'.ob 0)

end OAI.NumberTheory.Langlands.LatticeModifications.Peak
