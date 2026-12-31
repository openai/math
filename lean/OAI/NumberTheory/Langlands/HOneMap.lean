module

public import OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Boundary
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap
import OAI.NumberTheory.Langlands.Hyper.H.Transport

/-!
# Functoriality on first cohomology
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory Hyper

lemma DisplayMap.lifts {k : Type} [CommRing k] {D E : Display k}
    [IsSite D] [IsSite E] (F : DisplayMap D E) :
    Lifts F.functor D.J E.J :=
  fun _ _ => F.pull_mem

namespace H1

variable {R : Type} [Field R]
  {C D E : Type 1} [SmallCategory C] [SmallCategory D] [SmallCategory E]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {I : GrothendieckTopology E}
  {P : Cᵒᵖ ⥤ ModuleCat.{1} R} {Q : Dᵒᵖ ⥤ ModuleCat.{1} R}
  {S : Eᵒᵖ ⥤ ModuleCat.{1} R}

lemma map_along {F G : D ⥤ C} (hf : Lifts F K J) (hg : Lifts G K J)
    (f : F.op ⋙ P ⟶ Q) (g : G.op ⋙ P ⟶ Q)
    (α : F ⟶ G)
    (h : ∀ X x, appm f X (resm P (α.app X) x) = appm g X x)
    (x : H1 J P) : map hf f x = map hg g x :=
  Subtype.ext (H.transport_along (V := (asSys P).single 0) (W := (asSys Q).single 0)
    hf hg (asHom f) (asHom g) α h _)

lemma map_comp {F : D ⥤ C} {G : E ⥤ D}
    (hf : Lifts F K J) (hg : Lifts G I K)
    (f : F.op ⋙ P ⟶ Q) (g : G.op ⋙ Q ⟶ S)
    (a : (G ⋙ F).op ⋙ P ⟶ S)
    (h : ∀ X x, appm g X (appm f (G.obj X) x) = appm a X x)
    (x : H1 J P) : map hg g (map hf f x) = map (hf.comp hg) a x :=
  Subtype.ext (H.transport_coherent (V := (asSys P).single 0)
    (W := (asSys Q).single 0) (U := (asSys S).single 0)
    hf hg (hf.comp hg) (asHom f) (asHom g) (asHom a) (𝟙 _)
    (fun X y => (h X _).trans (congrArg (appm a X) (DFunLike.congr_fun (resm_id P _) y))) _)

end H1

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites

namespace OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Comparison

open CategoryTheory FundamentalCurve.Sites

variable {k : Type} [CommRing k] {X Y Z : Display k} {F F' : DisplayMap Y X}
  {P Q R : Type} [AddCommGroup P] [Module ℝ P] [AddCommGroup Q] [Module ℝ Q]
  [AddCommGroup R] [Module ℝ R]
  {A : Extension X P} {B : Extension Y Q} {C : Extension Z R}
  [IsSite X] [IsSite Y] [IsSite Z]

/-- Map on first cohomology of coefficients. -/
def mapOne (m : Comparison A B F) : H1 X.J A.A →ₗ[ℝ] H1 Y.J B.A :=
  H1.map F.lifts m.onA.hom

lemma mapOne_id (x : H1 X.J A.A) : (id A).mapOne x = x :=
  (H1.map_id_functor _ _).trans (H1.post_id _)

lemma mapOne_along (m : Comparison A B F)
    (e : F.functor ⟶ F'.functor) (x) :
    (m.along e).mapOne x = m.mapOne x :=
  (H1.map_along F.lifts F'.lifts m.onA.hom (m.along e).onA.hom e (fun _ _ => rfl) x).symm

lemma mapOne_comp {G : DisplayMap Z Y}
    (m : Comparison A B F) (n : Comparison B C G) (x) :
    (m.comp n).mapOne x = n.mapOne (m.mapOne x) :=
  (H1.map_comp F.lifts G.lifts m.onA.hom n.onA.hom (m.comp n).onA.hom
    (fun _ _ => rfl) x).symm

lemma mapOne_boundary (m : Comparison A B F) (x) :
    m.mapOne (A.boundary x) = B.boundary (m.validMap x) :=
  m.boundary F.lifts x

end OAI.NumberTheory.Langlands.HeckeLFunctions.Lift.Extension.Comparison
