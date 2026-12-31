module

public import OAI.NumberTheory.Langlands.SplitGeneric
public import OAI.NumberTheory.Langlands.PlacesRestrict

/-!
# Places over generic split primes
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.Filter

variable (F K : Type) [Field F] [NumberField F] [Field K] [NumberField K]

/-- Places over `splitGeneric`. -/
noncomputable def splitGenericPlaces : Filter (FinPlace F) :=
  comap FinPlace.p splitGeneric

variable {F K}

lemma eventually_splitGenericPlaces_iff {P : FinPlace F → Prop} :
    (∀ᶠ v in splitGenericPlaces F, P v) ↔
      ∀ᶠ q in splitGeneric, ∀ v, v.p = q → P v :=
  eventually_comap

lemma splitGenericPlaces_le_cofinite : splitGenericPlaces F ≤ cofinite :=
  (comap_mono splitGeneric_le_cofinite).trans (comap_cofinite_le FinPlace.p)

lemma FinPlace.tendsto_splitGeneric :
    Tendsto FinPlace.p (splitGenericPlaces F) splitGeneric :=
  tendsto_iff_comap.mpr le_rfl

lemma map_splitGenericPlaces_restrict (i : F →+* K) :
    (splitGenericPlaces K).map (fun v ↦ v.restrict i) = splitGenericPlaces F := by
  apply Filter.ext
  exact fun s ↦ by
    change (∀ᶠ v in splitGenericPlaces K, v.restrict i ∈ s) ↔ ∀ᶠ v in splitGenericPlaces F, v ∈ s
    rw [eventually_splitGenericPlaces_iff, eventually_splitGenericPlaces_iff]
    refine eventually_congr (Eventually.of_forall fun q ↦ ⟨?_, ?_⟩)
    · intro h v hv
      obtain ⟨w, rfl⟩ := FinPlace.restrict_surjective i v
      exact h w ((w.p_restrict i).symm.trans hv)
    · intro h w hw
      exact h _ ((w.p_restrict i).trans hw)


lemma tendsto_splitGenericPlaces_restrict (i : F →+* K) :
    Tendsto (fun v ↦ v.restrict i) (splitGenericPlaces K) (splitGenericPlaces F) :=
  (map_splitGenericPlaces_restrict i).le

end OAI.NumberTheory.Langlands

