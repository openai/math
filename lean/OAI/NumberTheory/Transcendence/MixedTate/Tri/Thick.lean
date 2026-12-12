module

public import Mathlib.CategoryTheory.Localization.Composition
public import Mathlib.CategoryTheory.Triangulated.Subcategory
public import OAI.NumberTheory.Transcendence.MixedTate.Tri.Cell
public import OAI.NumberTheory.Transcendence.MixedTate.Cell.Tests

/-!
# Thick subcategory and localization of cells

* The plain `Cell.Thick` is exactly thick closure in `HCell`.
* Ordinary localization at "cone in `Thick`" is the Verdier
  localization of `HCell`, and conversely.
* `Cell.weak`: API for "cone in `Thick`", including roof calculus.
* Also general lemmas on thick Verdier quotients, in particular
  saturation of the morphism property and the kernel characterization.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence

open CategoryTheory Limits Pretriangulated

namespace Verdier

section

variable {C D : Type*} [Category* C] [Category* D]
  (L : C ⥤ D) (W : MorphismProperty C) [L.IsLocalization W] {X Y : C}

lemma roof [W.HasRightCalculusOfFractions] (u : L.obj X ⟶ L.obj Y) :
    ∃ (A : C) (s : A ⟶ X) (f : A ⟶ Y), W s ∧ L.map s ≫ u = L.map f := by
  obtain ⟨m,rfl⟩ := Localization.exists_rightFraction L W u
  exact ⟨_,_,_,m.hs,m.map_s_comp_map ..⟩

lemma coroof [W.HasLeftCalculusOfFractions] (u : L.obj X ⟶ L.obj Y) :
    ∃ (A : C) (f : X ⟶ A) (s : Y ⟶ A), W s ∧ u ≫ L.map s = L.map f := by
  obtain ⟨m,rfl⟩ := Localization.exists_leftFraction L W u
  exact ⟨_,_,_,m.hs,m.map_comp_map_s ..⟩

end

variable {C D : Type*} [Category* C] [Category* D]
  [HasZeroObject C] [Preadditive C] [HasShift C ℤ]
  [∀ (n : ℤ), (shiftFunctor C n).Additive] [Pretriangulated C]
  (P : ObjectProperty C)
  [P.IsTriangulated] [P.IsStableUnderRetracts]
  (L : C ⥤ D)

lemma zeroTrW (X : C) :
    P.trW (0 : X ⟶ X) ↔ P X := by
  obtain ⟨_, g, _, T⟩ := distinguished_cocone_triangle (0 : X ⟶ X)
  refine (P.trW_iff_of_distinguished _ T).trans ⟨fun e => ?_,
    fun x => P.ext_of_isTriangulatedClosed₃ _ T x x⟩
  obtain ⟨r, hr⟩ := Triangle.yoneda_exact₂ _ T (𝟙 X) (zero_comp ..)
  exact P.prop_of_retract ⟨g,r,hr.symm⟩ e

section

variable [IsTriangulated C] [L.IsLocalization P.trW]

omit [P.IsStableUnderRetracts] in
lemma factor_of_map_zero {X Y : C} (f : X ⟶ Y) (h : L.map f = L.map 0) :
    ∃ (Z : C) (_ : P Z) (g : X ⟶ Z) (k : Z ⟶ Y), f = g ≫ k := by
  obtain ⟨_, s, ⟨_, g, _, T, e⟩, hs⟩ :=
    (P.trW.map_eq_iff_precomp L ..).mp h
  obtain ⟨k,hk⟩ := Triangle.yoneda_exact₂ _ T f (hs.trans (comp_zero ..))
  exact ⟨_,e,g,k,hk⟩

lemma kernel_id (X : C) :
    L.map (𝟙 X) = L.map 0 ↔ P X := by
  constructor
  · intro h
    obtain ⟨_,e,g,k,hk⟩ := factor_of_map_zero P L _ h
    exact P.prop_of_retract ⟨g,k,hk.symm⟩ e
  · intro x
    have := Localization.inverts L _ _ ((zeroTrW P _).mpr x)
    rw [← cancel_mono (L.map (0 : X ⟶ X)), ← L.map_comp, ← L.map_comp, Category.id_comp,
      comp_zero]

lemma kernel_obj [HasZeroMorphisms D] [L.PreservesZeroMorphisms] (X : C) :
    IsZero (L.obj X) ↔ P X := by
  rw [← kernel_id P L, L.map_id, L.map_zero, IsZero.iff_id_eq_zero]

lemma saturated_triangulated
    [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
    [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
    [L.CommShift ℤ] [L.IsTriangulated] {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ P.trW f := by
  obtain ⟨_, _, _, T⟩ := distinguished_cocone_triangle f
  exact (Triangle.isZero₃_iff_isIso₁ _ (L.map_distinguished _ T)).symm.trans
    ((kernel_obj P L _).trans (P.trW_iff_of_distinguished _ T).symm)

lemma saturated {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ P.trW f := by
  refine ⟨fun h => (saturated_triangulated P P.trW.Q f).mp ?_,
    Localization.inverts L _ _⟩
  let e := Localization.fac P.trW.Q (Localization.inverts _ P.trW) L
  rw [← NatIso.isIso_map_iff e]
  exact inferInstanceAs (IsIso ((Localization.lift P.trW.Q (Localization.inverts _ P.trW) L).map (L.map f)))

end

lemma two_out_of_three [IsTriangulated C] :
    P.trW.HasTwoOutOfThreeProperty := by
  have h : P.trW = (MorphismProperty.isomorphisms _).inverseImage P.trW.Q := by
    ext
    exact (saturated P P.trW.Q _).symm
  rw [h]
  infer_instance

lemma iso_neg_iff {E : Type*} [Category* E] [Preadditive E]
    {X Y : E} (f : X ⟶ Y) : IsIso (-f) ↔ IsIso f := by
  have h {g : X ⟶ Y} [IsIso g] : IsIso (-g) :=
    ⟨-inv g, by simp, by simp⟩
  exact ⟨fun i => neg_neg f ▸ h (g := -f), fun i => h⟩

end Verdier

namespace Cell

variable {C : Type*} [Category* C] (G : Cell C → Prop) {A B : Cell C}

/-! ## Thick subcategory -/

/-- `Thick` as an object property on cells up to homotopy. -/
@[implicit_reducible] def hthick : ObjectProperty (HCell C) :=
  fun X => Thick G X.as

lemma hthick_obj : hthick G ((hproj C).obj A) ↔ Thick G A := Iff.rfl

instance : (hthick G).IsStableUnderRetracts where
  of_retract {X Y} := by
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    obtain ⟨Y,rfl⟩ := hproj_surjective C Y
    rintro ⟨i,r,h⟩
    obtain ⟨i,rfl⟩ := (hproj C).map_surjective i
    obtain ⟨r,rfl⟩ := (hproj C).map_surjective r
    change Thick G Y → Thick G X
    exact Thick.retract i r ((hproj_eq_iff ..).mp
      (by rw [(hproj C).map_comp, (hproj C).map_id, h]))

instance : (hthick G).IsStableUnderShift ℤ where
  isStableUnderShiftBy n := ⟨by
    intro X h
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    exact (hthick G).prop_of_iso (((hproj C).commShiftIso n).app X) (Thick.shift n h)⟩

instance : (hthick G).IsTriangulatedClosed₃ :=
  .mk' (by
    intro T t u v
    obtain ⟨_, _, f, ⟨e⟩⟩ := (hproj_triangle_iff T).mp t
    apply (hthick G).prop_of_iso (Triangle.π₃.mapIso e).symm
    apply Thick.cone f
    · exact (hthick G).prop_of_iso (Triangle.π₁.mapIso e) u
    · exact (hthick G).prop_of_iso (Triangle.π₂.mapIso e) v)

instance : (hthick G).IsTriangulated where
  exists_zero := ⟨_, (hproj C).map_isZero (isZero_empty C), Thick.empty⟩
  toIsTriangulatedClosed₂ := .of_isTriangulatedClosed₃

variable {G}

lemma Thick.cone_iff_of_source (f : A ⟶ B) (h : Thick G A) :
    Thick G (Cell.cone f) ↔ Thick G B :=
  ⟨(hthick G).ext_of_isTriangulatedClosed₂ _ (hproj_triangle f) h, Thick.cone f h⟩

lemma Thick.cone_iff_of_target (f : A ⟶ B) (h : Thick G B) :
    Thick G (Cell.cone f) ↔ Thick G A :=
  ⟨(hthick G).ext_of_isTriangulatedClosed₁ _ (hproj_triangle f) h,
    fun g => Thick.cone f g h⟩

lemma Thick.shift_iff (n : ℤ) : Thick G (A.shift n) ↔ Thick G A := by
  let e := ((hproj C).commShiftIso n).app A
  exact ((hthick G).prop_iff_of_iso e).trans
    ((hthick G).prop_shift_iff_of_isStableUnderShift _ _)

section

variable {D : Type*} [Category* D] [HasZeroObject D] [Preadditive D]
  [HasShift D ℤ] [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  (P : ObjectProperty D) [P.IsTriangulated] [P.IsStableUnderRetracts]
  {F : Cell C ⥤ D} [F.CommShift ℤ]

lemma ExactCell.thick (p : ExactCell F) (h : ∀ X, G X → P (F.obj X)) (x : Thick G A) :
    P (F.obj A) := by
  induction x with
  | of g => exact h _ g
  | empty =>
    have := p.additive
    exact P.prop_of_isZero (F.map_isZero (isZero_empty C))
  | retract i r h _ ih =>
    exact P.prop_of_retract
      ⟨F.map i,F.map r,by rw [← F.map_comp, p.homotopic _ _ h, F.map_id]⟩ ih
  | shift n _ ih => exact P.prop_of_iso ((F.commShiftIso n).app _).symm (P.le_shift n _ ih)
  | cone f _ _ a b => exact P.ext_of_isTriangulatedClosed₃ _ (p f) a b


lemma ExactCell.thick_zero (p : ExactCell F)
    (h : ∀ X, G X → IsZero (F.obj X)) (x : Thick G A) : IsZero (F.obj A) := by
  let Z : ObjectProperty D := IsZero
  have : Z.IsStableUnderRetracts :=
    ⟨fun r e => (IsZero.iff_id_eq_zero _).mpr (by
      rw [← r.retract, IsZero.eq_of_src e r.r 0, comp_zero])⟩
  have : Z.IsTriangulated := {
    isStableUnderShiftBy n := ⟨fun _ e => (shiftFunctor D n).map_isZero e⟩
    toIsTriangulatedClosed₂ := .mk' (fun _ t => Triangle.isZero₂_of_isZero₁₃ _ t)
  }
  exact p.thick Z h x

end

lemma hthick_le_iff (P : ObjectProperty (HCell C)) [P.IsTriangulated]
    [P.IsStableUnderRetracts] :
    hthick G ≤ P ↔ ∀ X, G X → P ((hproj C).obj X) :=
  ⟨fun h _ x => h _ (Thick.of x), fun h X x =>
    exactCell_hproj.thick (A := X.as) P h x⟩

lemma DGF.thick {C' : Type*} [Category* C'] (F : DGF C C')
    {G' : Cell C' → Prop} (h : ∀ X, G X → Thick G' (F.obj X)) (x : Thick G A) :
    Thick G' (F.obj A) :=
  (exactCell_hproj.dg F).thick (hthick G') h x

/-! ## Projection is a localization -/

/-- Homotopy equivalences. -/
@[implicit_reducible] def hequiv (C : Type*) [Category* C] :
    MorphismProperty (Cell C) :=
  fun _ _ f => IsIso ((hproj C).map f)

lemma map_eq_of_homotopic {D : Type*} [Category* D] (F : Cell C ⥤ D)
    (inv : (hequiv C).IsInvertedBy F) (f g : A ⟶ B) (h : Homotopic f g) :
    F.map f = F.map g :=
  map_eq_of_homotopic_aux F h (inv _ ((exactCell_hproj.π_iso _).mp
    ((exactCell_hproj.cone_iso _).mpr (by infer_instance))))

def hprojLocalization (D : Type*) [Category* D] :
    Localization.StrictUniversalPropertyFixedTarget (hproj C) (hequiv C) D where
  inverts := fun _ _ _ h => h
  lift F inv := hlift F (fun _ _ => map_eq_of_homotopic F inv)
  fac _ _ := rfl
  uniq _ _ h := Quotient.lift_unique' _ _ _ h

instance : (hproj C).IsLocalization (hequiv C) :=
  Functor.IsLocalization.mk' _ _ (hprojLocalization _) (hprojLocalization _)

/-! ## Weak equivalences -/

variable (G)

/-- Weak equivalences generated by `G`. -/
@[implicit_reducible]
def weak : MorphismProperty (Cell C) := fun _ _ f => Thick G (cone f)

lemma weak_iff (f : A ⟶ B) :
    weak G f ↔ (hthick G).trW ((hproj C).map f) :=
  ((hthick G).trW_iff_of_distinguished _ (hproj_triangle f)).symm

lemma weak_eq : weak G = (hthick G).trW.inverseImage (hproj C) := by
  ext; exact weak_iff _ _

lemma hequiv_le_weak : hequiv C ≤ weak G := by
  intro X Y f h
  rw [weak_iff]
  change IsIso ((hproj C).map f) at h
  exact (hthick G).trW_of_isIso _

instance : (weak G).IsMultiplicative := by rw [weak_eq]; infer_instance
instance : (weak G).RespectsIso := by rw [weak_eq]; infer_instance
instance : (weak G).HasTwoOutOfThreeProperty := by
  have := Verdier.two_out_of_three (hthick G)
  rw [weak_eq]; infer_instance
instance : (weak G).IsCompatibleWithShift ℤ where
  condition n := by
    ext X Y f
    rw [MorphismProperty.inverseImage_iff, weak_iff, weak_iff]
    exact ((hthick G).trW.arrow_mk_iso_iff
      (Arrow.isoOfNatIso ((hproj C).commShiftIso n) (Arrow.mk f))).trans
      (MorphismProperty.IsCompatibleWithShift.iff _ _ _)

lemma weak_shift_iff (f : A ⟶ B) (n : ℤ) :
    weak G (shiftMap f n) ↔ weak G f :=
  MorphismProperty.IsCompatibleWithShift.iff _ f n

lemma map_weak : (weak G).map (hproj C) = (hthick G).trW := by
  rw [weak_eq]
  refine le_antisymm ((MorphismProperty.map_le_iff ..).mpr le_rfl) ?_
  intro X Y f
  obtain ⟨X,rfl⟩ := hproj_surjective C X
  obtain ⟨Y,rfl⟩ := hproj_surjective C Y
  obtain ⟨f,rfl⟩ := (hproj C).map_surjective f
  exact fun h => MorphismProperty.map_mem_map _ _ _ h

/-! ## Localization -/

variable {D : Type*} [Category* D]

lemma isLocalization_weak_iff (F : HCell C ⥤ D) :
    (hproj C ⋙ F).IsLocalization (weak G) ↔ F.IsLocalization (hthick G).trW := by
  constructor
  · intro h
    exact Functor.IsLocalization.of_comp (hproj C) F _ _ _
      (hequiv_le_weak G) (map_weak G).symm
  · intro h
    exact Functor.IsLocalization.comp _ F (hequiv C) (hthick G).trW _
      (fun _ _ f hf => Localization.inverts F _ _ ((weak_iff G f).mp hf))
      (hequiv_le_weak G) (map_weak G).ge

section
variable (L : Cell C ⥤ D) [L.IsLocalization (weak G)]

include G

lemma weakLoc_homotopic (f g : A ⟶ B) (h : Homotopic f g) :
    L.map f = L.map g :=
  map_eq_of_homotopic L (fun _ _ _ x =>
    Localization.inverts L _ _ (hequiv_le_weak G _ x)) f g h

/-- Factorization through `HCell`. -/
abbrev weakL := hlift L (fun _ _ => weakLoc_homotopic G L)

lemma weakL_obj : (weakL G L).obj ((hproj C).obj A) = L.obj A := rfl
lemma weakL_map (f : A ⟶ B) : (weakL G L).map ((hproj C).map f) = L.map f := rfl

lemma weakL_isLocalization : (weakL G L).IsLocalization (hthick G).trW :=
  (isLocalization_weak_iff ..).mp ‹L.IsLocalization _›

attribute [local instance] weakL_isLocalization

lemma weakLoc_iso_iff (f : A ⟶ B) : IsIso (L.map f) ↔ weak G f :=
  (Verdier.saturated (hthick G) (weakL G L) ((hproj C).map f)).trans
    (weak_iff G _).symm

lemma weakLoc_zero_iff [HasZeroMorphisms D] [L.PreservesZeroMorphisms] :
    IsZero (L.obj A) ↔ Thick G A := by
  rw [IsZero.iff_id_eq_zero, ← L.map_id, ← L.map_zero]
  exact Verdier.kernel_id (hthick G) (weakL G L) ((hproj C).obj A)

/-! ### Roof calculus -/

lemma weakLoc_roof (u : L.obj A ⟶ L.obj B) :
    ∃ (X : Cell C) (s : X ⟶ A) (f : X ⟶ B), weak G s ∧ L.map s ≫ u = L.map f := by
  obtain ⟨X,s,f,h,e⟩ := Verdier.roof (weakL G L) (hthick G).trW
    (X := (hproj C).obj A) (Y := (hproj C).obj B) u
  obtain ⟨X,rfl⟩ := hproj_surjective C X
  obtain ⟨s,rfl⟩ := (hproj C).map_surjective s
  obtain ⟨f,rfl⟩ := (hproj C).map_surjective f
  exact ⟨X, s, f, (weak_iff G s).mpr h, e⟩

lemma weakLoc_coroof (u : L.obj A ⟶ L.obj B) :
    ∃ (X : Cell C) (f : A ⟶ X) (s : B ⟶ X), weak G s ∧ u ≫ L.map s = L.map f := by
  obtain ⟨X,f,s,h,e⟩ := Verdier.coroof (weakL G L) (hthick G).trW
    (X := (hproj C).obj A) (Y := (hproj C).obj B) u
  obtain ⟨X,rfl⟩ := hproj_surjective C X
  obtain ⟨s,rfl⟩ := (hproj C).map_surjective s
  obtain ⟨f,rfl⟩ := (hproj C).map_surjective f
  exact ⟨X, f, s, (weak_iff G s).mpr h, e⟩

lemma weakLoc_map_eq_iff (f g : A ⟶ B) :
    L.map f = L.map g ↔
      ∃ (X : Cell C) (s : X ⟶ A), weak G s ∧ Homotopic (s ≫ f) (s ≫ g) := by
  refine ((hthick G).trW.map_eq_iff_precomp (weakL G L)
    ((hproj C).map f) ((hproj C).map g)).trans ?_
  constructor
  · rintro ⟨X,s,h,e⟩
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    obtain ⟨s,rfl⟩ := (hproj C).map_surjective s
    exact ⟨X,s,(weak_iff G s).mpr h,(hproj_eq_iff ..).mp e⟩
  · rintro ⟨X,s,h,e⟩
    exact ⟨_,_,(weak_iff G s).mp h,(hproj_eq_iff ..).mpr e⟩

lemma weakLoc_map_eq_iff_post (f g : A ⟶ B) :
    L.map f = L.map g ↔
      ∃ (X : Cell C) (s : B ⟶ X), weak G s ∧ Homotopic (f ≫ s) (g ≫ s) := by
  refine ((hthick G).trW.map_eq_iff_postcomp (weakL G L)
    ((hproj C).map f) ((hproj C).map g)).trans ?_
  constructor
  · rintro ⟨X,s,h,e⟩
    obtain ⟨X,rfl⟩ := hproj_surjective C X
    obtain ⟨s,rfl⟩ := (hproj C).map_surjective s
    exact ⟨X,s,(weak_iff G s).mpr h,(hproj_eq_iff ..).mp e⟩
  · rintro ⟨X,s,h,e⟩
    exact ⟨_,_,(weak_iff G s).mp h,(hproj_eq_iff ..).mpr e⟩

end

variable {G} {T : Cell C}

lemma weak_ore (f : A ⟶ B) {s : T ⟶ B} (hs : weak G s) :
    ∃ (X : Cell C) (t : X ⟶ A) (g : X ⟶ T), weak G t ∧ Homotopic (t ≫ f) (g ≫ s) := by
  obtain ⟨@⟨X,t,h,g⟩,e⟩ :=
    (MorphismProperty.LeftFraction.mk ((hproj C).map f) _
      ((weak_iff G s).mp hs)).exists_rightFraction
  obtain ⟨X,rfl⟩ := hproj_surjective C X
  obtain ⟨t,rfl⟩ := (hproj C).map_surjective t
  obtain ⟨g,rfl⟩ := (hproj C).map_surjective g
  exact ⟨_,t,g,(weak_iff G t).mpr h,(hproj_eq_iff ..).mp e⟩

lemma weak_coore (f : A ⟶ B) {s : A ⟶ T} (hs : weak G s) :
    ∃ (X : Cell C) (g : T ⟶ X) (t : B ⟶ X), weak G t ∧ Homotopic (f ≫ t) (s ≫ g) := by
  obtain ⟨@⟨X,g,t,h⟩,e⟩ :=
    (MorphismProperty.RightFraction.mk _ ((weak_iff G s).mp hs)
      ((hproj C).map f)).exists_leftFraction
  obtain ⟨X,rfl⟩ := hproj_surjective C X
  obtain ⟨t,rfl⟩ := (hproj C).map_surjective t
  obtain ⟨g,rfl⟩ := (hproj C).map_surjective g
  exact ⟨_,g,t,(weak_iff G t).mpr h,(hproj_eq_iff ..).mp e⟩

/-! ## Structures on a localization -/

namespace WeakLoc

variable (G) (L : Cell C ⥤ D) [L.IsLocalization (weak G)]

attribute [local instance] weakL_isLocalization

@[implicit_reducible]
def preadditive : Preadditive D :=
  Localization.preadditive (weakL G L) (hthick G).trW

lemma additive :
    letI := preadditive G L
    L.Additive := by
  let := preadditive G L
  have : (weakL G L).Additive :=
    Localization.functor_additive _ (hthick G).trW
  exact inferInstanceAs (hproj C ⋙ weakL G L).Additive

variable {E : Type*} [Category* E] [Preadditive E]
variable [Preadditive D]

include G in
lemma additive_iff [L.Additive] (F : D ⥤ E) :
    F.Additive ↔ (L ⋙ F).Additive := by
  refine ⟨fun h => by infer_instance, fun h => ?_⟩
  rw [Localization.functor_additive_iff (weakL G L) (hthick G).trW F]
  have : (hproj C ⋙ weakL G L ⋙ F).Additive := h
  exact (hproj C).additive_of_full_essSurj_comp _

variable [HasShift D ℤ] [L.CommShift ℤ]

include G L in
lemma shift_additive [L.Additive] (n : ℤ) : (shiftFunctor D n).Additive :=
  (additive_iff G L _).mpr (Functor.additive_of_iso (L.commShiftIso n))

variable [HasZeroObject D] [∀ (n : ℤ), (shiftFunctor D n).Additive]

@[implicit_reducible]
def pretriangulated [L.Additive] : Pretriangulated D :=
  Triangulated.Localization.pretriangulated (weakL G L) (hthick G).trW

lemma exactCell [L.Additive] :
    letI := pretriangulated G L
    ExactCell L := by
  let := pretriangulated G L
  have : (weakL G L).IsTriangulated :=
    Triangulated.Localization.isTriangulated_functor _ (hthick G).trW
  intro X Y f
  exact isomorphic_distinguished _
    ((weakL G L).map_distinguished _ (hproj_triangle f)) _
    (hliftTriangleIso L _ _).symm

variable [Pretriangulated D] (p : ExactCell L)
include G p

lemma isTriangulated : IsTriangulated D := by
  have : (weakL G L).IsTriangulated := p.hlift_triangulated _
  exact Triangulated.Localization.isTriangulated (weakL G L) (hthick G).trW

lemma triangle_iff (R : Triangle D) :
    R ∈ distTriang D ↔
      ∃ (X Y : Cell C) (f : X ⟶ Y), Nonempty (R ≅ L.mapTriangle.obj (coneTriangle f)) := by
  constructor
  · have : (weakL G L).IsTriangulated := p.hlift_triangulated _
    have := Localization.essSurj_mapArrow (weakL G L) (hthick G).trW
    rw [(weakL G L).distTriang_iff]
    rintro ⟨R',e,r⟩
    obtain ⟨_,_,f,⟨e'⟩⟩ := (hproj_triangle_iff _).mp r
    exact ⟨_,_,f,⟨e ≪≫ (weakL G L).mapTriangle.mapIso e' ≪≫
      hliftTriangleIso L _ _⟩⟩
  · rintro ⟨_,_,f,⟨e⟩⟩
    exact isomorphic_distinguished _ (p f) _ e

variable [HasShift E ℤ] [HasZeroObject E]
  [∀ (n : ℤ), (shiftFunctor E n).Additive] [Pretriangulated E]

lemma triangulated_iff (F : D ⥤ E) [F.CommShift ℤ] :
    F.IsTriangulated ↔ ExactCell (L ⋙ F) := by
  refine ⟨fun h => p.comp F, fun h => ⟨fun R r => ?_⟩⟩
  obtain ⟨_,_,f,⟨e⟩⟩ := (triangle_iff G L p _).mp r
  exact isomorphic_distinguished _ (h f) _
    (F.mapTriangle.mapIso e ≪≫ (L.mapTriangleCompIso F).symm.app _)

end WeakLoc

/-! ## Exact realizations -/

section

variable [HasZeroObject D] [Preadditive D] [HasShift D ℤ]
  [∀ (n : ℤ), (shiftFunctor D n).Additive] [Pretriangulated D]
  {F : Cell C ⥤ D} [F.CommShift ℤ]

lemma ExactCell.inverts_weak (p : ExactCell F) (h : ∀ X, G X → IsZero (F.obj X)) :
    (weak G).IsInvertedBy F :=
  fun _ _ f x => (p.cone_iso f).mp (p.thick_zero h x)

lemma DGF.weak {C' : Type*} [Category* C'] (F : DGF C C')
    {G' : Cell C' → Prop} (h : ∀ X, G X → Thick G' (F.obj X)) (f : A ⟶ B) (x : weak G f) :
    weak G' (F.mapHom f) :=
  Thick.of_iso (F.coneIso f).symm (F.thick h x)

end

/-! ## Model localization -/

variable (G)

/-- One model of the localization at weak equivalences.
Morphisms can live in universe `max u v 1` here. -/
abbrev WeakCat :=
  (hthick G).trW.Localization

abbrev weakQ : Cell C ⥤ WeakCat G :=
  hproj C ⋙ (hthick G).trW.Q

instance : (weakQ G).IsLocalization (weak G) :=
  (isLocalization_weak_iff G _).mpr inferInstance

lemma exactCell_weakQ : ExactCell (weakQ G) :=
  exactCell_hproj.comp _

lemma thick_iff : Thick G A ↔ IsZero ((weakQ G).obj A) :=
  (weakLoc_zero_iff G (weakQ G)).symm

lemma thick_iff_id :
    Thick G A ↔ (weakQ G).map (𝟙 A) = 0 := by
  rw [thick_iff, IsZero.iff_id_eq_zero, (weakQ G).map_id]

lemma weak_inCone_iff (f : A ⟶ B) :
    weak G (inCone f) ↔ Thick G A :=
  (weak_iff G _).trans
    ((hthick G).trW_iff_of_distinguished' _ (hproj_triangle f))

lemma weak_πCone_iff (f : A ⟶ B) :
    weak G (πCone f) ↔ Thick G B := by
  rw [← weakLoc_iso_iff G (weakQ G), thick_iff,
    (exactCell_weakQ G).π_iso f, (weakQ G).map_neg]
  exact (Verdier.iso_neg_iff _).symm

lemma weak_homotopic {f g : A ⟶ B} (h : Homotopic f g) :
    weak G f ↔ weak G g := by
  rw [weak_iff, weak_iff, (hproj_eq_iff ..).mpr h]

lemma thick_iff_of_weak {f : A ⟶ B} (h : weak G f) :
    Thick G A ↔ Thick G B :=
  letI := (weakLoc_iso_iff G (weakQ G) f).mpr h
  (thick_iff G).trans ((asIso ((weakQ G).map f)).isZero_iff.trans (thick_iff G).symm)

lemma weak_zero_iff :
    weak G (0 : A ⟶ B) ↔ Thick G A ∧ Thick G B := by
  rw [← weakLoc_iso_iff G (weakQ G), thick_iff, thick_iff, (weakQ G).map_zero]
  exact isIsoZero_iff_source_target_isZero _ _

end Cell

end OAI.NumberTheory.Transcendence
