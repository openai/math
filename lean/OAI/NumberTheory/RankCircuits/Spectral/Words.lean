module

public import OAI.NumberTheory.RankCircuits.Spectral.Stacks

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.Spectral

variable {X C I J K : Type*}

/-- Glue colorwise containments up to color scalars. -/
theorem Below.by_color [Finite C] (c : X → C) {U V : Submodule ℂ (X → ℂ)}
    (h : ∀ b : C,
      let p : {x // c x = b} → X := Subtype.val
      Below (pull p U) (pull p V)) :
    Below U (V * pull c ⊤) := by
  classical
  let := Fintype.ofFinite C
  unfold Below at h
  dsimp only at h
  choose k nz ok using h
  refine ⟨fun x => k (c x) ⟨x,rfl⟩, fun x => nz _ _, fun u hu => ?_⟩
  choose v hv e using fun b => mem_pull.mp (ok b _ (pull_mem _ hu))
  have eq : (fun x => k (c x) ⟨x,rfl⟩) * u =
      ∑ b, v b * (fun x => if b = c x then 1 else 0) := by
    funext x
    simp only [Finset.sum_apply,Pi.mul_apply,mul_ite,mul_one,mul_zero,Finset.sum_ite_eq',
      Finset.mem_univ,ite_true]
    exact (congrFun (e _) ⟨x,rfl⟩).symm
  rw [eq]
  exact Submodule.sum_mem _ fun b _ => Submodule.mul_mem_mul (hv b)
    (mem_pull.mpr ⟨fun z => if b = z then 1 else 0, Submodule.mem_top, rfl⟩)

variable [Field K] (φ : K →+* ℂ)

open Classical in
def word (a : I → X → K) (s : I → Prop) : X → K :=
  ∏ᶠ i, if s i then a i else 1

theorem word_none (a : I → X → K) : word a (fun _ => False) = 1 := by simp [word]

theorem word_one [Finite I] (a : I → X → K) (i : I) :
    word a (fun j => j = i) = a i := by
  let := Fintype.ofFinite I
  simp only [word,finprod_eq_prod_of_fintype]
  rw [Finset.prod_eq_single_of_mem i (Finset.mem_univ _) (fun j _ ne => ite_eq_right ne), ite_eq_left rfl]

theorem word_insert [Finite I] (a : I → X → K) (s : I → Prop) (i : I) (hi : ¬s i) :
    word a (fun j => j = i ∨ s j) = a i * word a s := by
  classical
  let := Fintype.ofFinite I
  rw [← word_one a i]
  simp only [word,finprod_eq_prod_of_fintype,← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun j _ => by by_cases h : j = i <;> simp [h,hi]

open Classical in
theorem cells_prop (u : X → ℂ) :
    cell u = cards (fun b : Prop => if b then u else 1) := by
  unfold cell cards
  congr 1
  ext z
  simp only [Set.mem_insert_iff,Set.mem_singleton_iff,Set.mem_range]
  constructor
  · rintro (rfl | rfl)
    · exact ⟨False, by simp⟩
    · exact ⟨True, by simp⟩
  · rintro ⟨b,rfl⟩; by_cases h : b <;> simp [h]

theorem sheets_word [Fintype I] (a : I → X → K) :
    sheets φ (word a) = ∏ i, cell (φ ∘ a i) := by
  simp only [cells_prop,cards_prod,sheets]
  congr 1; funext s x
  simp only [Function.comp_apply,word,finprod_eq_prod_of_fintype,Finset.prod_apply,map_prod]
  exact Finset.prod_congr rfl fun i _ => by by_cases h : s i <;> simp [h]

theorem one_mem_sheets_word (a : I → X → K) : 1 ∈ sheets φ (word a) := by
  refine Submodule.subset_span (Set.mem_range.mpr ⟨fun _ => False,?_⟩)
  rw [word_none]; funext; exact map_one _

/-- The words of a can be bought from the words of d, modulo color scalars. -/
def Pays (c : X → C) (a : I → X → K) (d : J → X → K) : Prop :=
  let budget := overlays (word d) (patches _ c)
  ReadsWith φ (word a) budget budget

theorem Pays.by_color [Finite X] [Finite C] [Fintype I] [Fintype J]
    (c : X → C) {a : I → X → K} {d : J → X → K}
    (h : ∀ b : C,
      let p : {x // c x = b} → X := Subtype.val
      Below (∏ i, cell (φ ∘ a i ∘ p)) (∏ j, cell (φ ∘ d j ∘ p))) :
    Pays φ c a d := by
  apply ReadsWith.of_below (one_mem_sheets_word φ a)
  change Below (sheets φ (word a)) (sheets φ _)
  rw [sheets_overlays,sheets_word,sheets_word]
  refine Below.trans (Below.by_color c ?_)
    (Below.of_le (mul_le_mul' le_rfl (pull_le_sheets φ (map_one _) (map_zero _) c)))
  intro b p
  simp only [map_prod,pull_cell]
  exact h b

end OAI.NumberTheory.RankCircuits.Spectral
