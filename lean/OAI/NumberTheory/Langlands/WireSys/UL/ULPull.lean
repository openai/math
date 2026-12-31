module

public import OAI.NumberTheory.Langlands.WireSys.UL
public import OAI.NumberTheory.Langlands.WireSys.Over
public import OAI.NumberTheory.Langlands.RankUL.ULPull

/-!
# Rank ultraproduct of pulled-back wire systems
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace UL

universe u

variable {C D : Ac.{u}} [Tensor C] [Tensor D] {I : Type*} {U : UFrame I}
variable {S : I → WireSys C} {T : WireSys C} (Q : UL U S T) (F : TFun D C)

/-- Pullback of the rank ultraproduct is a rank ultraproduct. -/
def pull : UL U (fun i => (S i).pull F) (T.pull F) where
  toRankUL := Q.toRankUL.pull F.toAF
  cls_cyl Y X p := by
    change Q.cls (fun i => (S i).map (F.mul X Y).hom ((S i).ten.cyl _ (p i))) =
      T.map _ (T.ten.cyl _ (Q.cls p))
    rw [Q.cls_map, Q.cls_cyl]

@[simp] theorem pullEmb_pull_cls {X} (p : ∀ i, ((S i).pull F).pred X) :
    T.pullEmb F ((Q.pull F).cls p) = Q.cls (fun i => (S i).pullEmb F (p i)) := rfl

end UL
end OAI.NumberTheory.Langlands.WireSys
