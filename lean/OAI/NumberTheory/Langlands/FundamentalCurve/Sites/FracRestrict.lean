module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Generation
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.CoverMap

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory

variable {k : Type} [CommRing k] {D E E' : Display k} (F : DisplayMap D E)
variable {X Y : D.Test} {U V : E.Patch}

namespace Frac

theorem restrict_on [IsSite D] [IsSiteMap F] (I : Frac U) (X : D.Test) :
    (I.restrict F).on X = I.on (F.obj X) := by
  refine le_antisymm ?_ (le_restrict_on F I X)
  intro x hx
  refine I.of_locally (((mem_restrict F).mp hx).map F ?_)
  intro Y f hf Z g
  rw [← U.pull_pull]
  exact I.pull_mem _ hf

@[simp] theorem restrict_id (I : Frac U) : I.restrict (.id E) = I :=
  sat_on I

variable [IsSite D] [IsSite E]

theorem restrict_sat {M : Family U} (h : Stable M) :
    (sat M).restrict F = sat (fun X => M (F.obj X)) := by
  refine le_antisymm ((restrict_le F).mpr ?_) (sat_mono (fun X => h.le_sat (F.obj X)))
  intro X x hx
  rw [mem_sat] at hx ⊢
  simp only [U.restrict_pull]
  exact hx.comap F

@[simp] theorem restrict_one : (1 : Frac U).restrict F = 1 :=
  restrict_sat F stable_one

theorem restrict_mul (I J : Frac U) :
    (I * J).restrict F = I.restrict F * J.restrict F := by
  rw [mul_def, restrict_sat F (I.stable.mul J.stable)]
  exact sat_mul (I.stable.restrict F) (J.stable.restrict F)

theorem restrict_image (I : Frac U) (h : V ≤ U) :
    (I.image h).restrict F = (I.restrict F).image (Display.Patch.restrict_mono h F) := by
  rw [image, restrict_sat F (I.stable.rawImage h)]
  exact (image_sat _ (I.stable.restrict F)).symm

theorem restrict_frac (I : E.Eqn) :
    (I.frac U).restrict F = (I.restrict F).frac (U.restrict F) :=
  restrict_sat F I.stable_raw

theorem restrict_restrict (G : DisplayMap E E') {W : E'.Patch} (I : Frac W) :
    (I.restrict G).restrict F = I.restrict (F.comp G) :=
  restrict_sat F (I.stable.restrict G)

/-- Restriction as a monotone monoid homomorphism. -/
noncomputable def restrictHom (U : E.Patch) :
    OrderMonoidHom (Frac U) (Frac (U.restrict F)) where
  toFun I := I.restrict F
  map_one' := restrict_one F
  map_mul' := restrict_mul F
  monotone' _ _ := restrict_mono F

@[simp] theorem restrictHom_apply (I : Frac U) : restrictHom F U I = I.restrict F := rfl

end Frac

namespace Display.Patch
variable (U)

theorem restrict_extend (f : Y ⟶ X) (M : U.At (F.obj X)) :
    (U.restrict F).extend f M = U.extend (F.map f) M := by
  rw [extend, extend, U.restrict_pull]

variable [IsSite D] [IsSite E]

theorem loc_le_restrict (f : Y ⟶ X) (M : U.At (F.obj X)) :
    U.loc (F.map f) M ≤ (U.restrict F).loc f M := by
  intro x hx
  rw [mem_loc] at hx ⊢
  refine (hx.comap F).mono (fun Z g hg => ?_)
  rw [U.restrict_pull, U.restrict_extend, F.map_comp]
  exact hg

theorem restrict_loc [IsSiteMap F] (f : Y ⟶ X) (M : U.At (F.obj X)) :
    (U.restrict F).loc f M = U.loc (F.map f) M := by
  refine le_antisymm ?_ (U.loc_le_restrict F f M)
  intro x hx
  rw [mem_loc] at hx ⊢
  refine hx.map F ?_
  intro Z g hg W a
  rw [U.restrict_pull, U.restrict_extend, F.map_comp] at hg
  rw [← U.pull_pull, Category.assoc, ← U.extend_extend]
  exact U.mem_extend _ hg

end Display.Patch

namespace Frac
variable [IsSite D] [IsSite E] {I J : Frac U}

theorem Generated.restrict {M : U.At (F.obj X)} (h : I.Generated M) :
    (I.restrict F).Generated (X := X) M where
  le := h.le.trans (le_restrict_on F I X)
  gen f := by
    intro x hx
    refine (U.restrict F).loc_of_locally (((mem_restrict F).mp hx).mono ?_)
    intro Z g hg
    rw [U.restrict_pull]
    exact U.loc_le_restrict F (g ≫ f) M (h.gen _ hg)

theorem GeneratedAt.restrict (h : I.GeneratedAt (F.obj X)) :
    (I.restrict F).GeneratedAt X :=
  (h.generated.restrict F).generatedAt

theorem LocallyGenerated.restrict (h : I.LocallyGenerated) :
    (I.restrict F).LocallyGenerated :=
  fun X => ((h (F.obj X)).comap F).mono (fun _ _ hg => hg.restrict F)

variable [IsSiteMap F]

omit [IsSite E] in
theorem GeneratedAt.restrict_multiplies (h : I.GeneratedAt (F.obj X))
    (x : U.sections (F.obj X)) :
    (I.restrict F).Multiplies (J.restrict F) X x ↔ I.Multiplies J (F.obj X) x := by
  refine ⟨fun h' => h.multiplies (fun y hy => ?_), fun h' => h'.restrict F⟩
  rw [← restrict_on F J X]
  exact h'.mul_mem (le_restrict_on F I X hy)

theorem LocallyGenerated.restrict_multiplies (h : I.LocallyGenerated)
    (x : U.sections (F.obj X)) :
    (I.restrict F).Multiplies (J.restrict F) X x ↔ I.Multiplies J (F.obj X) x := by
  refine ⟨fun h' => .of_locally (((h (F.obj X)).comap F).map F ?_), fun h' => h'.restrict F⟩
  intro Y f hf Z g
  rw [← U.pull_pull]
  apply Multiplies.pull
  apply (GeneratedAt.restrict_multiplies F hf _).mp
  rw [← U.restrict_pull]
  exact h'.pull f

theorem LocallyGenerated.restrict_colon (h : I.LocallyGenerated) (J : Frac U) :
    (J.colon I).restrict F = (J.restrict F).colon (I.restrict F) := by
  refine ext (fun X => ?_)
  rw [restrict_on]
  exact Submodule.ext (fun x => (h.restrict_multiplies F x).symm)

end Frac
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
