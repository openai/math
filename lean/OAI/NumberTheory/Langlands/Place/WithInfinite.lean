module

public import OAI.NumberTheory.Langlands.PlacesDefs

/-!
# Adding all infinite places to an exceptional set
-/

@[expose] public section

open NumberField Filter

namespace OAI.NumberTheory.Langlands.Place

variable {F : Type} [Field F] [NumberField F]

/-- View a finite set of finite places as a set of places by adding all infinite places. -/
noncomputable def withInfinite (S : Finset (FinPlace F)) : Finset (Place F) :=
  (S.disjSum Finset.univ).map equivSum.symm.toEmbedding

@[simp]
theorem finite_mem_withInfinite {S : Finset (FinPlace F)} {v : FinPlace F} :
    finite v ∈ withInfinite S ↔ v ∈ S := by
  rw [withInfinite, Finset.mem_map_equiv]
  exact Finset.inl_mem_disjSum

@[simp]
theorem infinite_mem_withInfinite (S : Finset (FinPlace F)) (v : InfinitePlace F) :
    infinite v ∈ withInfinite S := by
  rw [withInfinite, Finset.mem_map_equiv]
  exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)

@[to_additive]
theorem prod_withInfinite {M : Type*} [CommMonoid M]
    (S : Finset (FinPlace F)) (f : Place F → M) :
    ∏ v ∈ withInfinite S, f v =
      (∏ v ∈ S, f (finite v)) * ∏ v, f (infinite v) := by
  rw [withInfinite, Finset.prod_map, Finset.prod_disjSum]
  rfl

theorem withInfinite_mono : Monotone (withInfinite (F := F)) := by
  intro S T h v
  cases v with
  | finite _ =>
    rw [finite_mem_withInfinite, finite_mem_withInfinite]
    exact fun hv => h hv
  | infinite => exact fun _ => infinite_mem_withInfinite ..

theorem tendsto_withInfinite : Tendsto (withInfinite (F := F)) atTop atTop := by
  refine tendsto_atTop.2 fun T => ?_
  change ∀ᶠ S in atTop, T ⊆ withInfinite S
  simp only [Finset.subset_iff, eventually_all_finset]
  rintro (v | v) _
  · simpa only [finite_mem_withInfinite] using eventually_finset_mem_atTop v
  · exact Eventually.of_forall (fun S => infinite_mem_withInfinite S v)

end OAI.NumberTheory.Langlands.Place
