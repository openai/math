module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Dense
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Functions
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.FracRestrict
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.Invertible
public import OAI.NumberTheory.Langlands.FundamentalCurve.Sites.SpaceGlue

@[expose] public section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Sites

open CategoryTheory


noncomputable section

variable {k l : Type} [CommRing k] [CommRing l] {e : Retag k l}
  {D : Display k} {E : Display l} (F : View e D E)

namespace View

/-- Comparing pull from the affine base. -/
def pullBaseIso {A : Type*} [Category* A] (P : (Aff l)ᵒᵖ ⥤ A) :
    F.functor.op ⋙ E.pullBase P ≅ D.pullBase (e.functor.op ⋙ P) :=
  NatIso.ofComponents (fun _ => .refl _) (fun f => by
    erw [Iso.refl_hom, Iso.refl_hom, Category.comp_id, Category.id_comp]
    change P.map (baseMap (F.map f.unop)).op = P.map (e.map (baseMap f.unop)).op
    rw [F.base_map])

def restrictBase (P : (Aff l)ᵒᵖ ⥤ Type*) (s : (E.pullBase P).sections) :
    (D.pullBase (e.functor.op ⋙ P)).sections :=
  (Functor.sectionsFunctor _).map (F.pullBaseIso P).hom (F.functor.op.sectionsPrecomp s)

theorem restrictBase_bijective [IsSite D] [IsSite E] [IsDenseView F]
    (P : (Aff l)ᵒᵖ ⥤ Type*) (h : Presheaf.IsSheaf E.J (E.pullBase P)) :
    Function.Bijective (F.restrictBase P) :=
  ((Functor.sectionsFunctor _).mapIso (F.pullBaseIso P)).toEquiv.bijective.comp
    (F.sections_bijective _ h)

end View

theorem Display.isSheaf_opens (D : Display k) [IsSite D] :
    Presheaf.IsSheaf D.J (D.pullBase (opensBase k)) := by
  rw [isSheaf_iff_basic]
  intro X c u hu
  change ∀ i, TopologicalSpace.Opens (c.Y i).base.space at u
  let s : Set X.base.space := ⋃ i, spaceMap (baseMap (c.f i)) '' (u i : Set _)
  have hs : IsOpen s :=
    isOpen_iUnion (fun i => c.basic.space_open i _ (u i).isOpen)
  have hem (i) : spaceMap (baseMap (c.f i)) ⁻¹' s = (u i : Set _) := by
    apply Set.ext
    intro x
    refine ⟨fun hx => ?_, fun hx => Set.mem_iUnion.mpr ⟨i, x, hx, rfl⟩⟩
    obtain ⟨j, y, hy, eq⟩ := Set.mem_iUnion.mp hx
    obtain ⟨P, p, q, _, sq, sq'⟩ := (c.vflat j).exists_square (c.f i)
    obtain ⟨z, rfl, rfl⟩ := space_square sq' eq.symm
    have e := hu i j _ p q sq.w
    exact (congrArg (fun t => z ∈ (t : TopologicalSpace.Opens _)) e).mpr hy
  refine ⟨show TopologicalSpace.Opens _ from ⟨s, hs⟩, fun i => ?_,
    fun v hv => ?_⟩
  · change (_ : TopologicalSpace.Opens (c.Y i).base.space) = u i
    exact SetLike.coe_injective (hem i)
  change TopologicalSpace.Opens X.base.space at v
  change v = (⟨s, hs⟩ : TopologicalSpace.Opens _)
  apply SetLike.ext
  intro x
  obtain ⟨i, y, rfl⟩ := c.basic.joint x
  have hi := congrArg (fun t => y ∈ (t : TopologicalSpace.Opens _)) (hv i)
  exact Iff.of_eq <| hi.trans (congrArg (fun t => y ∈ t) (hem i)).symm

namespace Display.Eqn

/-- Restriction. -/
abbrev view (I : E.Eqn) (F : View e D E) : D.Eqn where
  on X := I.on (F.obj X)
  map f := by
    have h := I.map (F.map f)
    rw [F.base_map] at h
    exact h

@[simp] theorem view_on (I : E.Eqn) (X : D.Test) :
    (I.view F).on X = I.on (F.obj X) := rfl

theorem view_mono {I J : E.Eqn} (h : I ≤ J) : I.view F ≤ J.view F := fun _ => h _

variable [IsSite D] [IsSite E] [IsDenseView F]

theorem view_bijective : Function.Bijective (fun I : E.Eqn => I.view F) :=
  sectionsEquiv.symm.bijective.comp
    ((F.restrictBase_bijective _ E.isSheaf_ideals).comp sectionsEquiv.bijective)

theorem view_le_iff {I J : E.Eqn} : I.view F ≤ J.view F ↔ I ≤ J :=
  ⟨fun h => by
    apply sup_eq_right.mp
    apply (view_bijective F).injective
    have eq : (I ⊔ J).view F = I.view F ⊔ J.view F := rfl
    exact eq.trans (sup_eq_right.mpr h), view_mono F⟩

def viewIso : E.Eqn ≃o D.Eqn where
  __ := Equiv.ofBijective _ (view_bijective F)
  map_rel_iff' := view_le_iff F

end Display.Eqn

namespace Display.Patch

/-- Restriction. -/
abbrev view (I : E.Patch) (F : View e D E) : D.Patch where
  on X := I.on (F.obj X)
  map f := by
    have h := I.map (F.map f)
    rw [F.base_map] at h
    exact h

@[simp] theorem view_on (I : E.Patch) (X : D.Test) :
    (I.view F).on X = I.on (F.obj X) := rfl

theorem view_mono {I J : E.Patch} (h : I ≤ J) : I.view F ≤ J.view F := fun _ => h _

variable [IsSite D] [IsSite E] [IsDenseView F]

theorem view_bijective : Function.Bijective (fun I : E.Patch => I.view F) :=
  sectionsEquiv.symm.bijective.comp
    ((F.restrictBase_bijective _ E.isSheaf_opens).comp sectionsEquiv.bijective)

theorem view_le_iff {I J : E.Patch} : I.view F ≤ J.view F ↔ I ≤ J :=
  ⟨fun h => sup_eq_right.mp ((view_bijective F).injective (sup_eq_right.mpr h)), view_mono F⟩

def viewIso : E.Patch ≃o D.Patch where
  __ := Equiv.ofBijective _ (view_bijective F)
  map_rel_iff' := view_le_iff F

end Display.Patch

theorem Display.Patch.view_pull (U : E.Patch) {X Y : D.Test} (f : X ⟶ Y) :
    (U.view F).pull f = U.pull (F.map f) := by
  unfold pull Reg.pull
  congr 1
  rw [F.base_map]; rfl

namespace Frac

variable [IsSite D] {U : E.Patch}

section site
variable [IsSiteView F]

/-- Restriction. -/
def view (I : Frac U) : Frac (U.view F) where
  on X := I.on (F.obj X)
  pull_mem f _ h := by rw [U.view_pull]; exact I.pull_mem _ h
  of_locally h := by
    refine I.of_locally (F.mapLocally h ?_)
    intro Y f hf Z g
    rw [← U.pull_pull]
    rw [U.view_pull] at hf
    exact I.pull_mem _ hf

@[simp] theorem view_on (I : Frac U) (X : D.Test) : (I.view F).on X = I.on (F.obj X) := rfl

theorem view_mono {I J : Frac U} (h : I ≤ J) : I.view F ≤ J.view F := fun _ => h _

variable [IsSite E]

theorem view_sat {M : Family U} (h : Stable M) :
    (sat M).view F = sat (fun X => M (F.obj X)) := by
  apply le_antisymm
  · intro X x hx
    rw [view_on, mem_sat] at hx
    rw [mem_sat]
    refine (F.comapLocally hx).mono ?_
    intro Y f hf
    rw [U.view_pull]
    exact hf
  · apply sat_le
    exact fun _ => h.le_sat _

theorem view_mul (I J : Frac U) :
    (I*J).view F = I.view F * J.view F :=
  view_sat F (I.stable.mul J.stable)

theorem view_frac (I : E.Eqn) :
    (I.frac U).view F = (I.view F).frac (U.view F) :=
  view_sat F I.stable_raw

end site

variable [IsSite E]

/-- Largest submodule pulling into a given one. -/
def unview (K : Frac (U.view F)) : Frac U where
  on Y := {
    carrier := {y | ∀ X (f : F.obj X ⟶ Y), U.pull f y ∈ K.on X}
    zero_mem' _ _ := by rw [map_zero]; exact Submodule.zero_mem _
    add_mem' hx hy X f := by rw [map_add]; exact Submodule.add_mem _ (hx X f) (hy X f)
    smul_mem' a _ hx X f := by rw [U.pull_smul]; exact Submodule.smul_mem _ _ (hx X f)
  }
  pull_mem g _ h X f := by rw [U.pull_pull]; exact h X _
  of_locally h X f := by
    refine K.of_locally ((F.comapLocally (h.pull f)).mono ?_)
    intro Z g hg
    rw [U.view_pull, U.pull_pull]
    simpa only [U.pull_id] using hg Z (𝟙 _)

theorem mem_unview {K : Frac (U.view F)} {Y} {y} :
    y ∈ (K.unview F).on Y ↔ ∀ X (f : F.obj X ⟶ Y), U.pull f y ∈ K.on X := .rfl

variable [IsDenseView F]

theorem view_unview (K : Frac (U.view F)) : (K.unview F).view F = K := by
  apply le_antisymm
  · intro X x hx
    simpa using (mem_unview F).mp hx X (𝟙 _)
  · intro X x hx Y f
    refine K.of_locally ((IsDenseView.full f).mono ?_)
    rintro Z g ⟨h,eh⟩
    rw [U.view_pull, U.pull_pull, ← eh, ← U.view_pull]
    exact K.pull_mem _ hx

omit [IsSite E] in
theorem view_le_iff {I J : Frac U} : I.view F ≤ J.view F ↔ I ≤ J := by
  refine ⟨fun h Y y hy => J.of_locally ((F.hit Y).mono ?_), view_mono F⟩
  rintro _ _ ⟨X,g,f,rfl⟩
  rw [← U.pull_pull]
  exact J.pull_mem _ (h X (I.pull_mem _ hy))

def viewIso : Frac U ≃o Frac (U.view F) where
  toFun := view F
  invFun := unview F
  right_inv := view_unview F
  map_rel_iff' := view_le_iff F
  left_inv I := by
    apply le_antisymm <;> rw [← view_le_iff F, view_unview]

theorem view_isInvertible (m I : Frac U) :
    IsInvertible (m.view F) (I.view F) ↔ IsInvertible m I := by
  have eq (x y : Frac U) : x.view F = y.view F ↔ x = y := (viewIso F).injective.eq_iff
  unfold IsInvertible
  rw [← view_mul, eq, (viewIso (U := U) F).symm.toEquiv.exists_congr_left]
  refine and_congr_right' ?_
  apply exists_congr
  intro J
  change (_ * J.view F = _ ∧ _ * J.view F = J.view F) ↔ _
  rw [← view_mul, eq, ← view_mul, eq]

end Frac

end
end OAI.NumberTheory.Langlands.FundamentalCurve.Sites
