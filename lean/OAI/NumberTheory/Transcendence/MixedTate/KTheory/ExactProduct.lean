module

public import OAI.NumberTheory.Transcendence.MixedTate.KTheory.ExactSubcategory

/-! # Product probed categories -/

@[expose] public section
noncomputable section

open CategoryTheory Limits

namespace OAI.NumberTheory.Transcendence.MixedTate.KTheory

variable {C : Type} [SmallCategory C] [Preadditive C] [Probes C]

variable {D : Type} [SmallCategory D] [Preadditive D] [Probes D]

section
omit [Probes C] [Probes D]
open CategoryTheory.Prod

scoped instance : Preadditive (C × D) where
  homGroup X Y := inferInstanceAs (AddCommGroup ((X.1 ⟶ Y.1) × (X.2 ⟶ Y.2)))
  add_comp _ _ _ _ _ _ := hom_ext (Preadditive.add_comp ..) (Preadditive.add_comp ..)
  comp_add _ _ _ _ _ _ := hom_ext (Preadditive.comp_add ..) (Preadditive.comp_add ..)

scoped instance : (fst C D).Additive := ⟨rfl⟩
scoped instance : (snd C D).Additive := ⟨rfl⟩

end

open CategoryTheory.Prod

scoped instance : Probes (C × D) where
  Index := Probes.Index C ⊕ Probes.Index D
  probe := Sum.elim (fun i => fst C D ⋙ probe i) (fun i => snd C D ⋙ probe i)
  additive i := by cases i <;> simp only [Sum.elim_inl, Sum.elim_inr] <;> infer_instance
  faithful h :=
    hom_ext (probe_ext (fun i => h (.inl i))) (probe_ext (fun i => h (.inr i)))
  lift f g m r := by
    obtain ⟨a, ha⟩ := Probes.lift f.1 g.1 (fun i => m (.inl i)) (fun i => r (.inl i))
    obtain ⟨b, hb⟩ := Probes.lift f.2 g.2 (fun i => m (.inr i)) (fun i => r (.inr i))
    exact ⟨(a, b), hom_ext ha hb⟩
  descend f g e k := by
    obtain ⟨a, ha⟩ := Probes.descend f.1 g.1 (fun i => e (.inl i)) (fun i => k (.inl i))
    obtain ⟨b, hb⟩ := Probes.descend f.2 g.2 (fun i => e (.inr i)) (fun i => k (.inr i))
    exact ⟨(a, b), hom_ext ha hb⟩

variable {X Y Z : C × D}

lemma ses_prod_iff (f : X ⟶ Y) (g : Y ⟶ Z) :
    SES f g ↔ SES f.1 g.1 ∧ SES f.2 g.2 := by
  constructor
  · intro s
    exact ⟨⟨fun i => s.inj (.inl i), fun i => s.surj (.inl i), fun i => s.exact (.inl i)⟩,
      ⟨fun i => s.inj (.inr i), fun i => s.surj (.inr i), fun i => s.exact (.inr i)⟩⟩
  · rintro ⟨s, t⟩
    constructor <;> rintro (i | i)
    · exact s.inj i
    · exact t.inj i
    · exact s.surj i
    · exact t.surj i
    · exact s.exact i
    · exact t.exact i

lemma IsExactFn.fst : IsExactFn (fst C D) :=
  ⟨inferInstance, fun s => ((ses_prod_iff ..).mp s).1⟩

lemma IsExactFn.snd : IsExactFn (snd C D) :=
  ⟨inferInstance, fun s => ((ses_prod_iff ..).mp s).2⟩

lemma IsExactFn.pair {E : Type} [SmallCategory E] [Preadditive E] [Probes E]
    {F : E ⥤ C} {G : E ⥤ D} (h : IsExactFn F) (k : IsExactFn G) :
    IsExactFn (F.prod' G) :=
  ⟨⟨hom_ext h.add.map_add k.add.map_add⟩, fun s => (ses_prod_iff ..).mpr ⟨h.map s, k.map s⟩⟩

omit [Probes C] [Probes D] in
lemma isZero_prod_iff (X : C × D) :
    IsZero X ↔ IsZero X.1 ∧ IsZero X.2 := by
  simp only [IsZero.iff_id_eq_zero]
  exact Prod.ext_iff

def BiprodData.pair (b : BiprodData X.1 Y.1 Z.1) (c : BiprodData X.2 Y.2 Z.2) :
    BiprodData X Y Z :=
  ⟨(b.inl, c.inl), (b.inr, c.inr), (b.fst, c.fst), (b.snd, c.snd),
    hom_ext b.inl_fst c.inl_fst, hom_ext b.inl_snd c.inl_snd, hom_ext b.inr_fst c.inr_fst,
    hom_ext b.inr_snd c.inr_snd, hom_ext b.total c.total⟩

lemma adMono_prod_iff (f : X ⟶ Y) :
    AdMono f ↔ AdMono f.1 ∧ AdMono f.2 := by
  refine ⟨fun h => ⟨h.map .fst, h.map .snd⟩, ?_⟩
  rintro ⟨⟨Z, g, s⟩, ⟨Z', g', t⟩⟩
  exact ⟨(Z, Z'), (g, g'), (ses_prod_iff ..).mpr ⟨s, t⟩⟩

lemma adEpi_prod_iff (f : X ⟶ Y) :
    AdEpi f ↔ AdEpi f.1 ∧ AdEpi f.2 := by
  refine ⟨fun h => ⟨h.map .fst, h.map .snd⟩, ?_⟩
  rintro ⟨⟨Z, g, s⟩, ⟨Z', g', t⟩⟩
  exact ⟨(Z, Z'), (g, g'), (ses_prod_iff ..).mpr ⟨s, t⟩⟩

open scoped ZeroObject in
scoped instance [IsExact C] [IsExact D] : IsExact (C × D) where
  zero := ⟨⟨(0, 0), (isZero_prod_iff _).mpr ⟨isZero_zero _, isZero_zero _⟩⟩⟩
  biprods := ⟨fun X Y =>
    (show BiprodData X Y (_, _) from .pair (.std ..) (.std ..)).hasBinaryBiproduct⟩
  comp_mono := by
    intro _ _ _ _ _
    rw [adMono_prod_iff, adMono_prod_iff, adMono_prod_iff]
    exact fun h k => ⟨h.1.comp k.1, h.2.comp k.2⟩
  comp_epi := by
    intro _ _ _ _ _
    rw [adEpi_prod_iff, adEpi_prod_iff, adEpi_prod_iff]
    exact fun h k => ⟨h.1.comp k.1, h.2.comp k.2⟩

scoped instance [HasAllImages C] [HasAllImages D] : HasAllImages (C × D) where
  factor f := by
    obtain ⟨A, e, m, he, hm, h⟩ := HasAllImages.factor f.1
    obtain ⟨B, e', m', he', hm', h'⟩ := HasAllImages.factor f.2
    exact ⟨(A, B), (e, e'), (m, m'), (adEpi_prod_iff _).mpr ⟨he, he'⟩,
      (adMono_prod_iff _).mpr ⟨hm, hm'⟩, hom_ext h h'⟩

end OAI.NumberTheory.Transcendence.MixedTate.KTheory
