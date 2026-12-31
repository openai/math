module

public import OAI.NumberTheory.Langlands.PowerSaving
public import OAI.NumberTheory.Langlands.PrimeFact
public import Mathlib.NumberTheory.Padics.PadicNumbers
import Mathlib.FieldTheory.Galois.GaloisClosure
import OAI.NumberTheory.Langlands.GaloisBasic

/-!
# Generic primes splitting in a sufficiently large field

Packages quantification in the P7 label recovery theorem.
-/

public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter IntermediateField

variable (K L : Type) [Field K] [NumberField K] [Field L] [NumberField L]

private lemma eventually_embeds :
    ∀ᶠ E : FiniteGaloisIntermediateField ℚ (AlgClosure ℚ) in atTop,
      Nonempty (K →+* E) := by
  let A := AlgClosure ℚ
  let E₀ : FiniteGaloisIntermediateField ℚ A :=
    { normalClosure ℚ K A with
      finiteDimensional := normalClosure.is_finiteDimensional ..
      isGalois := IsGalois.normalClosure .. }
  filter_upwards [eventually_ge_atTop E₀] with E h
  let f : K →ₐ[ℚ] A := IsAlgClosed.lift
  exact ⟨(f.codRestrict E.toIntermediateField.toSubalgebra
    (fun x ↦ h (f.fieldRange_le_normalClosure ⟨x, rfl⟩))).toRingHom⟩

lemma exists_galois_enlargement :
    ∃ (F : Type) (_ : Field F) (_ : NumberField F), IsGalois ℚ F ∧
      Nonempty (K →+* F) ∧ Nonempty (L →+* F) := by
  obtain ⟨E, h⟩ := ((eventually_embeds K).and (eventually_embeds L)).exists
  let : NumberField E := {}
  exact ⟨E, inferInstance, inferInstance, E.isGalois, h⟩


/-- Generic among primes split completely in some sufficiently large number field.
"Generic" allows power-saving exceptions. -/
def splitGeneric : Filter Nat.Primes where
  sets := {s | ∃ (F : Type) (_ : Field F) (_ : NumberField F),
    ∀ᶠ p in powerSaving, Nonempty (F →+* ℚ_[p.val]) → p ∈ s}
  univ_sets := ⟨ℚ, inferInstance, inferInstance, Eventually.of_forall fun _ _ ↦ Set.mem_univ _⟩
  sets_of_superset := by
    rintro s t ⟨F, _, _, h⟩ hst
    exact ⟨F, inferInstance, inferInstance, h.mono fun _ hp he ↦ hst (hp he)⟩
  inter_sets := by
    rintro s t ⟨K, _, _, hs⟩ ⟨L, _, _, ht⟩
    obtain ⟨F, _, _, -, ⟨i⟩, ⟨j⟩⟩ := exists_galois_enlargement K L
    refine ⟨F, inferInstance, inferInstance, ?_⟩
    filter_upwards [hs, ht] with p hp hp'
    rintro ⟨e⟩
    exact ⟨hp ⟨e.comp i⟩, hp' ⟨e.comp j⟩⟩

lemma eventually_splitGeneric_imp {P : Nat.Primes → Prop}
    (h : ∀ᶠ p in powerSaving, Nonempty (K →+* ℚ_[p.val]) → P p) :
    ∀ᶠ p in splitGeneric, P p :=
  ⟨K, inferInstance, inferInstance, h⟩

lemma splitGeneric_le_powerSaving : splitGeneric ≤ powerSaving :=
  fun _ h ↦ eventually_splitGeneric_imp ℚ
    ((show ∀ᶠ _ in powerSaving, _ from h).mono fun _ hp _ ↦ hp)

lemma splitGeneric_le_cofinite : splitGeneric ≤ cofinite :=
  splitGeneric_le_powerSaving.trans powerSaving_le_cofinite

lemma eventually_embeds_splitGeneric : ∀ᶠ p in splitGeneric, Nonempty (K →+* ℚ_[p.val]) :=
  eventually_splitGeneric_imp K (Eventually.of_forall fun _ ↦ id)

/-- Make the auxiliary extension implicit in `splitGeneric` explicit. It is taken Galois,
containing any prescribed number field, so the condition of admitting a `p`-adic embedding
into the rational `p`-adics is that of complete splitting there. -/
lemma eventually_splitGeneric_iff {P : Nat.Primes → Prop} :
    (∀ᶠ p in splitGeneric, P p) ↔
      ∃ (F : Type) (_ : Field F) (_ : NumberField F),
        IsGalois ℚ F ∧ Nonempty (K →+* F) ∧
        ∀ᶠ p in powerSaving, Nonempty (F →+* ℚ_[p.val]) → P p := by
  constructor
  · rintro ⟨L, _, _, h⟩
    obtain ⟨F, _, _, hg, hi, ⟨j⟩⟩ := exists_galois_enlargement K L
    refine ⟨F, inferInstance, inferInstance, hg, hi, h.mono fun p hp ↦ ?_⟩
    rintro ⟨e⟩
    exact hp ⟨e.comp j⟩
  · rintro ⟨F, _, _, -, -, h⟩
    exact eventually_splitGeneric_imp F h

end OAI.NumberTheory.Langlands
