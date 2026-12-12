module

public import OAI.NumberTheory.Transcendence.MixedTate.DA.Triangulated

/-!
# Consequences of Galois relations

Admitting the relation makes the covering map an epi; maps respecting
the action descend. In DAgm, explicit section characterized by averaging.
-/

@[expose] public section
noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

namespace OAI.NumberTheory.Transcendence

namespace Cell

variable {C : Type*} [Category* C]
variable {X Y : C} (p : Y ⟶ X) {I : Type*} [Fintype I] (σ : I → (Y ⟶ Y))
    (h : ∀ i, σ i ≫ p = p)
variable {T : Type*} [Category* T] [HasShift T ℤ]
    (F : Cell C ⥤ T) [F.CommShift ℤ]


lemma epi_gal (e : IsIso (F.map (galMap p σ h))) :
    Epi (F.map (singleMap p)) := by
  let s := coneLift (0 : single X ⟶ single X) (𝟙 _) (by simp)
  let t := F.map s ≫ inv (F.map (galMap p σ h)) ≫ F.map (πCone (galDiff σ))
  have sec : t ≫ F.map (shiftMap (singleMap p) 1) = 𝟙 _ := by
    have sq : galMap p σ h ≫ πCone _ = πCone (galDiff σ) ≫ shiftMap (singleMap p) 1 :=
      coneMap_πCone ..
    rw [show t = _ from rfl, Category.assoc, Category.assoc, ← F.map_comp, ← sq,
      F.map_comp, IsIso.inv_hom_id_assoc, ← F.map_comp, lift_πCone, F.map_id]
  apply (shiftFunctor T (1 : ℤ)).epi_of_epi_map
  let d := F.map ((singleMap p)⟦(1 : ℤ)⟧')
  have : Epi (t ≫ F.map (shiftMap (singleMap p) 1)) := sec.symm ▸ inferInstanceAs (Epi (𝟙 _))
  have : Epi d := epi_of_epi t (F.map (shiftMap (singleMap p) 1))
  let u := (F.commShiftIso (1 : ℤ)).app (single Y)
  have h' : Epi (u.hom ≫ (F.map (singleMap p))⟦(1 : ℤ)⟧') := by
    unfold u
    rw (transparency := .instances) [Iso.app_hom, ← F.commShiftIso_hom_naturality]
    infer_instance
  exact epi_of_epi u.hom _

lemma gal_desc [HasZeroObject T] [Preadditive T]
    [∀ (n : ℤ), (shiftFunctor T n).Additive] [Pretriangulated T]
    (ex : ExactCell F) (e : IsIso (F.map (galMap p σ h)))
    {Z : T} (f : F.obj (single Y) ⟶ Z) (hf : F.map (galDiff σ) ≫ f = 0) :
    ∃ g, F.map (singleMap p) ≫ g = f := by
  obtain ⟨a,w⟩ := Triangle.yoneda_exact₂ _ (ex (galDiff σ)) f hf
  have sq : inCone (galDiff σ) ≫ galMap p σ h = singleMap p ≫ inCone _ := inCone_coneMap ..
  refine ⟨F.map (inCone (0 : single X ⟶ single X)) ≫ inv (F.map (galMap p σ h)) ≫ a, ?_⟩
  rw [← Category.assoc, ← F.map_comp, ← sq, F.map_comp, Category.assoc, IsIso.hom_inv_id_assoc]
  exact w.symm

end Cell

namespace DAgm

open Cell

variable {k : Type} [Field k]
variable {X Y : SmFT k} {p : Y ⟶ X} {I : Type} [Fintype I] [Nonempty I]
    {σ : I → (Y ⟶ Y)} (h : SmFT.Gal p σ)

lemma iso_galMap : IsIso ((Q k).map (galMap p σ h.over)) :=
  (iso_Q_iff _).mpr (Thick.of (.gal h))

include h

lemma epi_gal : Epi ((Q k).map (singleMap p)) :=
  Cell.epi_gal p σ h.over _ (iso_galMap h)

lemma gal_desc {Z : DAgm k} (a : (Q k).obj (single Y) ⟶ Z)
    (ha : ∀ i, (Q k).map (singleMap (σ i)) ≫ a = a) :
    ∃ g, (Q k).map (singleMap p) ≫ g = a := by
  refine Cell.gal_desc p σ h.over _ exactCell_Q (iso_galMap h) _ ?_
  simp [galDiff, Preadditive.sum_comp, Preadditive.sub_comp, ha]

lemma gal_section :
    ∃ t, t ≫ (Q k).map (singleMap p) = 𝟙 _ ∧
      (Q k).map (singleMap p) ≫ t =
        (Fintype.card I : ℚ)⁻¹ • (∑ i, (Q k).map (singleMap (σ i))) := by
  let a := (Fintype.card I : ℚ)⁻¹ • (∑ i, (Q k).map (singleMap (σ i)))
  have inv (i) : (Q k).map (singleMap (σ i)) ≫ a = a := by
    obtain ⟨e,he⟩ := h.perm i
    simp only [a, Linear.comp_smul, Preadditive.comp_sum, ← Functor.map_comp, ← singleMap_comp, he]
    rw [Equiv.sum_comp e (fun i => (Q k).map (singleMap (σ i)))]
  obtain ⟨t,r⟩ := gal_desc h a inv
  have := epi_gal h
  refine ⟨t,?_,r⟩
  rw [← cancel_epi ((Q k).map (singleMap p)), ← Category.assoc, r, Category.comp_id]
  simp only [a, Linear.smul_comp, Preadditive.sum_comp, ← Functor.map_comp, ← singleMap_comp,
    h.over, Finset.sum_const, Finset.card_univ]
  rw [← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀]
  exact_mod_cast Fintype.card_ne_zero

end DAgm

end OAI.NumberTheory.Transcendence
