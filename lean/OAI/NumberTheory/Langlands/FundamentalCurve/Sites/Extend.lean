module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SheafifyModule

/-! Linear extension by generators. -/

public section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites
open CategoryTheory

variable {k : Type} [CommRing k] {D : Display k} {R : Type} [Ring R]
variable {F G : D.Testᵒᵖ ⥤ ModuleCat.{1} R}

universe u
variable (T : D.Test → Type u) [∀ X, AddCommGroup (T X)] [∀ X, Module R (T X)]

theorem extendLinear
    (a : ∀ X, T X →ₗ[R] VAt F X) (b : ∀ X, T X →ₗ[R] VAt G X)
    (hG : Presheaf.IsSheaf D.J G)
    (hit : ∀ X (x : VAt F X), Locally X fun Y f => ∃ t, a Y t = resm F f x)
    (kill : ∀ X t, a X t = 0 → b X t = 0)
    (res : ∀ X Y (f : Y ⟶ X) t, ∃ u,
      resm F f (a X t) = a Y u ∧ resm G f (b X t) = b Y u) :
    ∃ p : F ⟶ G, ∀ X t, appm p X (a X t) = b X t := by
  have lift X (x : VAt F X) : ∃ y : VAt G X,
      ∀ Y (f : Y ⟶ X) t, a Y t = resm F f x → resm G f y = b Y t := by
    refine (existsUnique_glue (isSheaf_module_iff.mp hG)
      (fun {Y} (f : Y ⟶ X) z => ∃ t, a Y t = resm F f x ∧ z = b Y t) ?_ ?_ ?_).exists.imp
        (fun _ hy _ g _ ht => hy g _ ⟨_,ht,rfl⟩)
    · exact (hit X x).mono fun _ _ ⟨_,ht⟩ => ⟨_,_,ht,rfl⟩
    · rintro Y f _ ⟨t,ht,rfl⟩ Z g
      obtain ⟨u,hu,h⟩ := res Y Z g t
      exact ⟨u,by rw [resm_comp_apply,← ht,hu],h⟩
    · rintro Y f _ _ ⟨t,ht,rfl⟩ ⟨s,hs,rfl⟩
      show b Y t = b Y s
      rw [← sub_eq_zero,← map_sub]
      exact kill _ _ (by rw [map_sub,ht,hs,sub_self])
  choose q h using lift
  let p X : VAt F X →ₗ[R] VAt G X := {
    toFun := q X
    map_add' x y := Locally.eqm hG (by
      refine ((hit X x).and (hit X y)).mono ?_
      rintro Y f ⟨⟨t,ht⟩,s,hs⟩
      rw [h _ _ _ f (t+s) (by rw [map_add,map_add,ht,hs]), map_add,map_add,
        h _ _ _ _ t ht, h _ _ _ _ s hs])
    map_smul' c x := Locally.eqm hG (by
      refine (hit X x).mono ?_
      rintro Y f ⟨t,ht⟩
      rw [h _ _ _ f (c • t) (by rw [map_smul,map_smul,ht]), map_smul,map_smul,h _ _ _ _ t ht]
      rfl) }

  have nat {X Y} (f : Y ⟶ X) x : resm G f (q X x) = q Y (resm F f x) := by
    refine Locally.eqm hG ((hit Y (resm F f x)).mono ?_)
    rintro Z g ⟨t,ht⟩
    rw [← resm_comp_apply, h Y (resm F f x) Z g t ht]
    exact h _ _ _ _ t (by rw [resm_comp_apply]; exact ht)
  refine ⟨mkAppm p (fun _ _ => nat), fun X t => ?_⟩
  show q _ (a _ t) = _
  simpa using h X (a X t) X (𝟙 X) t (by simp)

end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
