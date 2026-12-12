module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated

@[expose] public section
noncomputable section

open CategoryTheory Limits CategoryTheory.Pretriangulated Preadditive
open AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.DAgm.Relative

open Cell

variable {k : Type} [Field k]
variable {U X V Y U' X' : SmFT k} {A B C : DAgm k}

@[implicit_reducible] def motive (U : SmFT k) : DAgm k := (Q k).obj (single U)

@[implicit_reducible] def mot (i : U ⟶ X) : motive U ⟶ motive X := (Q k).map (singleMap i)

@[simp] lemma mot_id : mot (𝟙 U) = 𝟙 _ := (singleFunctor _ ⋙ Q k).map_id U

@[reassoc] lemma mot_comp (i : U ⟶ X) (f : X ⟶ Y) :
    mot (i ≫ f) = mot i ≫ mot f :=
  (singleFunctor _ ⋙ Q k).map_comp i f

instance (i : U ⟶ X) [IsIso i] : IsIso (mot i) :=
  inferInstanceAs (IsIso ((singleFunctor _ ⋙ Q k).map i))

section Pair

variable (i : U ⟶ X) (j : V ⟶ Y) (a : U ⟶ V) (f : X ⟶ Y) (w : a ≫ j = i ≫ f)

@[implicit_reducible] def rel : DAgm k := (Q k).obj (Cell.pair i)

@[implicit_reducible] def into : motive X ⟶ rel i := (Q k).map (inCone _)

@[implicit_reducible] def bound : rel i ⟶ (motive U)⟦(1:ℤ)⟧ := -(Q k).map (πCone _)

lemma rel_triangle : Triangle.mk (mot i) (into i) (bound i) ∈ distTriang (DAgm k) :=
  triangle_distinguished _

section
include w

def relMap : rel i ⟶ rel j :=
  (Q k).map (pairMap i j a f w)

@[reassoc] lemma into_relMap :
    into i ≫ relMap i j a f w = mot f ≫ into j := by
  unfold into relMap mot
  simp only [pairMap, ← Functor.map_comp, inCone_coneMap]

@[reassoc] lemma relMap_bound :
    relMap i j a f w ≫ bound j = bound i ≫ (mot a)⟦1⟧' := by
  unfold relMap bound mot
  simp only [motive, rel, Cell.pair, shift_Q_obj, comp_neg, neg_comp, shift_Q_map, ← Functor.map_comp, pairMap, coneMap_πCone]

@[reassoc] lemma relMap_comp (l : U' ⟶ X') (b : V ⟶ U') (g : Y ⟶ X') (v) :
    relMap i j a f w ≫ relMap j l b g v =
      relMap i l (a ≫ b) (f ≫ g) (by rw [Category.assoc, v, ← Category.assoc, w, Category.assoc]) := by
  simp only [relMap, ← Functor.map_comp, pairMap, coneMap_comp, singleMap_comp]

end

@[simp] lemma relMap_id (h) : relMap i i (𝟙 _) (𝟙 _) h = 𝟙 _ := by
  simp only [rel, relMap, pairMap, singleMap_id, coneMap_id, (Q k).map_id]

lemma isIso_relMap_of_isIso (ha : IsIso (mot a)) (hf : IsIso (mot f)) :
    IsIso (relMap i j a f w) := by
  have h : mot i ≫ mot f = mot a ≫ mot j := by rw [← mot_comp, ← w, mot_comp]
  exact isIso₃_of_isIso₁₂ (Triangle.homMk _ _ _ _ _ h (into_relMap _ _ _ _ w)
    (relMap_bound _ _ _ _ w).symm) (rel_triangle i) (rel_triangle j) ha hf

lemma isIso_relMap_nis
    (h : IsNisExcision j.base.hom f.base.hom)
    (pb : IsPullback a.base.hom i.base.hom j.base.hom f.base.hom) :
    IsIso (relMap i j a f w) :=
  isIso_nis h pb

@[reassoc] lemma mot_into : mot i ≫ into i = 0 :=
  comp_distTriang_mor_zero₁₂ _ (rel_triangle i)

@[reassoc] lemma into_bound : into i ≫ bound i = 0 :=
  comp_distTriang_mor_zero₂₃ _ (rel_triangle i)

@[reassoc] lemma bound_mot : bound i ≫ (mot i)⟦1⟧' = 0 :=
  comp_distTriang_mor_zero₃₁ _ (rel_triangle i)

lemma into_exact (x : motive X ⟶ A) (hx : mot i ≫ x = 0) :
    ∃ z, x = into i ≫ z :=
  Triangle.yoneda_exact₂ _ (rel_triangle i) x hx

lemma bound_exact (z : rel i ⟶ A) (hz : into i ≫ z = 0) :
    ∃ t, z = bound i ≫ t :=
  Triangle.yoneda_exact₃ _ (rel_triangle i) z hz

/-- A class on U extends to X. -/
def Extends (x : motive U ⟶ A) : Prop :=
  ∃ y : motive X ⟶ A, mot i ≫ y = x

lemma extends_iff (x : motive U ⟶ A) :
    Extends i x ↔ bound i ≫ x⟦1⟧' = 0 := by
  constructor
  · rintro ⟨y,rfl⟩
    rw [Functor.map_comp, bound_mot_assoc, zero_comp]
  · intro hx
    obtain ⟨z,hz⟩ : ∃ z, x⟦1⟧' = (-(mot i)⟦1⟧') ≫ z :=
      Triangle.yoneda_exact₃ _ (rot_of_distTriang _ (rel_triangle i)) _ hx
    refine ⟨(shiftFunctor (DAgm k) (1:ℤ)).preimage (-z), ?_⟩
    apply (shiftFunctor (DAgm k) (1:ℤ)).map_injective
    rw [hz, Functor.map_comp, Functor.map_preimage, neg_comp, comp_neg]

lemma extends_iff_of_rel_iso (iso : IsIso (relMap i j a f w))
    (y : motive V ⟶ A) :
    Extends j y ↔ Extends i (mot a ≫ y) := by
  rw [extends_iff, extends_iff, ← cancel_epi (relMap i j a f w),
    comp_zero, relMap_bound_assoc, Functor.map_comp]

end Pair

lemma half_double (x : A ⟶ B) : (2:ℚ)⁻¹ • (x + x) = x := by
  rw [← two_smul ℚ x, inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)]

lemma zero_of_neg_eq {x : A ⟶ B} (h : -x = x) : x = 0 := by
  have e : x + x = 0 := neg_eq_iff_add_eq_zero.mp h
  rw [← half_double x, e, smul_zero]

section Anti

variable (i : U ⟶ X) (s : U ⟶ U) (t : X ⟶ X) (w : s ≫ i = i ≫ t)
    (hrel : relMap i i s t w = 𝟙 _)

include hrel

lemma extends_of_anti (u : motive U ⟶ A) (hu : mot s ≫ u = -u) :
    Extends i u := by
  rw [extends_iff]
  apply zero_of_neg_eq
  rw [← comp_neg, ← Functor.map_neg, ← hu, Functor.map_comp,
    ← relMap_bound_assoc i i s t w, hrel, Category.id_comp]

/-- An anti-invariant class lifts to an anti-invariant class. -/
lemma extend_anti (ht : t ≫ t = 𝟙 _) (u : motive U ⟶ A)
    (hu : mot s ≫ u = -u) :
    ∃ x, mot i ≫ x = u ∧ mot t ≫ x = -x := by
  obtain ⟨x, hx⟩ := extends_of_anti i s t w hrel u hu
  refine ⟨(2:ℚ)⁻¹ • (x - mot t ≫ x), ?_, ?_⟩
  · rw [Linear.comp_smul, comp_sub, ← mot_comp_assoc, ← w,
      mot_comp_assoc, hx, hu, sub_neg_eq_add, half_double]
  · rw [Linear.comp_smul, comp_sub, ← mot_comp_assoc, ht, mot_id,
      Category.id_comp, ← smul_neg, neg_sub]

lemma anti_zero (x : motive X ⟶ A) (hx : mot t ≫ x = -x)
    (hz : mot i ≫ x = 0) :
    x = 0 := by
  obtain ⟨z, rfl⟩ := into_exact i x hz
  apply zero_of_neg_eq
  rw [← hx, ← into_relMap_assoc i i s t w, hrel, Category.id_comp]

lemma anti_ext (x y : motive X ⟶ A) (hx : mot t ≫ x = -x)
    (hy : mot t ≫ y = -y) (h : mot i ≫ x = mot i ≫ y) :
    x = y := by
  rw [← sub_eq_zero]
  apply anti_zero i s t w hrel
  · rw [comp_sub, hx, hy, neg_sub']
  · rw [comp_sub, h, sub_self]

end Anti

section Double

def evenProj (t : X ⟶ X) : motive X ⟶ motive X :=
  (2:ℚ)⁻¹ • (𝟙 _ + mot t)

@[reassoc] lemma mot_evenProj (t : X ⟶ X) (ht : t ≫ t = 𝟙 _) :
    mot t ≫ evenProj t = evenProj t := by
  rw [evenProj, Linear.comp_smul, comp_add, Category.comp_id, ← mot_comp,
    ht, mot_id, add_comm]

lemma evenProj_comp (t : X ⟶ X) (x : motive X ⟶ A) (ht : mot t ≫ x = x) :
    evenProj t ≫ x = x := by
  rw [evenProj, Linear.smul_comp, add_comp, Category.id_comp, ht, half_double]

/-- Transfer property for a degree two cover. -/
def DoubleSplit (t : X ⟶ X) (f : X ⟶ Y) : Prop :=
  ∃ r, r ≫ mot f = 𝟙 _ ∧ mot f ≫ r = evenProj t

lemma DoubleSplit.epi {t : X ⟶ X} {f : X ⟶ Y}
    (h : DoubleSplit t f) : Epi (mot f) := by
  obtain ⟨_, hr, -⟩ := h
  exact epi_of_epi_fac hr

lemma DoubleSplit.desc {t : X ⟶ X} {f : X ⟶ Y}
    (h : DoubleSplit t f) (x : motive X ⟶ A) (hx : mot t ≫ x = x) :
    ∃ y, mot f ≫ y = x := by
  obtain ⟨r, _, hr⟩ := h
  exact ⟨r ≫ x, by rw [← Category.assoc, hr, evenProj_comp _ _ hx]⟩

namespace Double

variable (i : U ⟶ X) (j : V ⟶ Y) (s : U ⟶ U) (t : X ⟶ X)
    (a : U ⟶ V) (f : X ⟶ Y) (v : s ≫ i = i ≫ t)
    (w : a ≫ j = i ≫ f)
    (open_split : DoubleSplit s a)
    (iso : IsIso (relMap i j a f w))

include v open_split iso

lemma desc (x : motive X ⟶ A) (hx : mot t ≫ x = x) :
    ∃ y, mot f ≫ y = x := by
  -- Descend on open.
  obtain ⟨y₀,hy₀⟩ := open_split.desc (mot i ≫ x)
    (by rw [← mot_comp_assoc, v, mot_comp_assoc, hx])
  -- No obstruction to extending.
  have he : Extends j y₀ := by
    rw [extends_iff_of_rel_iso i j a f w iso, hy₀]
    exact ⟨x,rfl⟩
  obtain ⟨y,rfl⟩ := he
  -- Up to a class from the closed support, where pullback is an iso.
  obtain ⟨z,hz⟩ := into_exact i (x - mot f ≫ y)
    (by rw [comp_sub, ← mot_comp_assoc, ← w, mot_comp_assoc, hy₀, sub_self])
  refine ⟨into j ≫ inv (relMap i j a f w) ≫ z + y, ?_⟩
  rw [comp_add, ← into_relMap_assoc i j a f w,
    IsIso.hom_inv_id_assoc, ← hz, sub_add_cancel]

variable (hsa : s ≫ a = a) (htf : t ≫ f = f)
include hsa htf

omit open_split in
lemma bound_even : bound i ≫ (evenProj s)⟦1⟧' = bound i := by
  have hrel : relMap i i s t v = 𝟙 _ := by
    rw [← cancel_mono (relMap i j a f w)]
    simp only [relMap_comp, hsa, htf, Category.id_comp]
  rw [evenProj, Functor.map_smul, Functor.map_add, CategoryTheory.Functor.map_id,
    Linear.comp_smul, comp_add, Category.comp_id, ← relMap_bound i i s t v, hrel,
    Category.id_comp, half_double]

lemma epi : Epi (mot f) := by
  rw [epi_iff_cancel_zero]
  intro A y hy
  -- Vanishing on the open.
  have h : mot j ≫ y = 0 := by
    have := open_split.epi
    rw [← cancel_epi (mot a), ← mot_comp_assoc, w, mot_comp_assoc, hy, comp_zero, comp_zero]
  obtain ⟨z,rfl⟩ := into_exact j y h
  -- Support class becomes a boundary, so already a boundary by transfer.
  obtain ⟨b,hb⟩ := bound_exact i (relMap i j a f w ≫ z) (by rw [into_relMap_assoc, hy])
  obtain ⟨r, _, hr⟩ := open_split
  have hz : z = bound j ≫ r⟦1⟧' ≫ b := by
    rw [← cancel_epi (relMap i j a f w), hb, relMap_bound_assoc,
      ← Functor.map_comp_assoc, hr, ← Category.assoc,
      bound_even i j s t a f v w iso hsa htf]
  rw [hz, into_bound_assoc, zero_comp]

/-- To verify transfer it suffices to do so on the open complement
provided the map on closed supports is an iso. -/
theorem split (ht : t ≫ t = 𝟙 _) : DoubleSplit t f := by
  have := epi i j s t a f v w open_split iso hsa htf
  obtain ⟨r, hr⟩ := desc i j s t a f v w open_split iso _ (mot_evenProj t ht)
  refine ⟨r, ?_, hr⟩
  rw [← cancel_epi (mot f), ← Category.assoc, hr, Category.comp_id]
  exact evenProj_comp _ _ (by rw [← mot_comp, htf])

end Double
end Double

end OAI.NumberTheory.Transcendence.DAgm.Relative
