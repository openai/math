module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Comparison
public import OAI.NumberTheory.Langlands.FundamentalCurve.Forms.Deco.Display

/-! # Morphisms between restrictions of coefficient vectors over decorated rings -/

@[expose] public section

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift

open CategoryTheory FundamentalCurve.Sites FundamentalCurve.Forms

variable {k : Type} [Field k] {D D' D'' : Display k}
variable {U : Deco.Family D} {V : Deco.Family D'} {W : Deco.Family D''}
variable (T : VP (Deco.display k))
variable {F F' : DisplayMap D' D} {G : DisplayMap D'' D'}

/-- Restrict coefficients. -/
abbrev decPull (U : Deco.Family D) : VP D where
  obj X := VAt T (U.dec X.unop).test
  map f := ModuleCat.ofHom (resm T (U.hom f.unop).arrow)
  map_id X := (U.displayMap.functor.op ⋙ T).map_id X
  map_comp f g := (U.displayMap.functor.op ⋙ T).map_comp f g

/-- Decoration comparison induces a coefficient comparison. -/
def decMor (h : U.Mapping V F) : VMor F (decPull T U) (decPull T V) where
  app X := resm T (h X).arrow
  natural X Y f x := by
    have e : (V.hom f).arrow ≫ (h Y).arrow = (h X).arrow ≫ (U.hom (F.map f)).arrow := by
      apply Deco.arrow_ext
      rw [baseMap_comp, baseMap_comp, Deco.Hom.arrow_baseMap, Deco.Hom.arrow_baseMap,
        Deco.Hom.arrow_baseMap, Deco.Hom.arrow_baseMap, F.base_map]
      rfl
    exact (resm_comp_apply T (V.hom f).arrow (h Y).arrow x).symm.trans
      (by rw [e]; exact resm_comp_apply ..)

lemma decMor_id (h : U.Mapping U (.id D)) : decMor T h = VMor.id _ :=
  VMor.ext (funext fun _ => resm_id _ _)

lemma decMor_comp (h : U.Mapping V F) (h' : V.Mapping W G)
    (h'' : U.Mapping W (G.comp F)) :
    (decMor T h).comp (decMor T h') = decMor T h'' :=
  VMor.ext (funext fun X => (resm_comp T (h' X).arrow (h (G.obj X)).arrow).symm)

lemma decMor_along (h : U.Mapping V F) (h' : U.Mapping V F')
    (e : F.functor ⟶ F'.functor) (he : ∀ X, baseMap (e.app X) = 𝟙 _) :
    (decMor T h).along e = decMor T h' := by
  refine VMor.ext (funext fun X => ?_)
  have p : (h X).arrow ≫ (U.hom (e.app X)).arrow = (h' X).arrow := by
    apply Deco.arrow_ext
    exact he X
  exact (resm_comp T (h X).arrow (U.hom (e.app X)).arrow).symm.trans (congrArg _ p)

lemma decMor_coherent (h : U.Mapping V F) (h' : V.Mapping W G)
    {H : DisplayMap D'' D} (h'' : U.Mapping W H)
    (e : (G.comp F).functor ⟶ H.functor) (he : ∀ X, baseMap (e.app X) = 𝟙 _) :
    ((decMor T h).comp (decMor T h')).along e = decMor T h'' := by
  rw [decMor_comp T h h' (fun X => (h _).comp (h' X))]
  exact decMor_along T _ _ e he

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift
