module

public import OAI.NumberTheory.Langlands.WireSys.UL.ULHom
public import OAI.NumberTheory.Langlands.WireSys.Act

/-!
# Action on a rank ultraproduct
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WireSys

open scoped Ac

namespace UL

variable {C : Ac} [Tensor C] {I : Type} {U : UFrame I} {G : Type*} [Monoid G]
variable {S : I → WireSys C} {T : WireSys C} {X : C}
variable (Q : UL U S T) (a : ∀ i, (S i).RightAct G)

/-- Action induced coordinatewise. To use varying groups, precompose with projections. -/
def action : T.RightAct G where
  act g := Q.mapEmb Q (fun i => (a i).act g)
  act_one := by
    refine Emb.ext fun x => ?_
    obtain ⟨p, rfl⟩ := Q.surj x
    simp only [mapEmb_cls, RightAct.act_one, Emb.id_app]
  act_mul g h := by
    refine Emb.ext fun x => ?_
    obtain ⟨p, rfl⟩ := Q.surj x
    simp only [Emb.comp_app, mapEmb_cls, RightAct.act_mul_app]

@[simp] theorem action_cls (g : G) (p : ∀ i, (S i).pred X) :
    (Q.action a).act g (Q.cls p) = Q.cls (fun i => (a i).act g (p i)) :=
  Q.mapEmb_cls ..

end UL
end OAI.NumberTheory.Langlands.WireSys
