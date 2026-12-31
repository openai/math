module

public import OAI.NumberTheory.Langlands.LocalClosureEmbeddings

/-! Place associated to an embedding into a local field or its algebraic closure. -/

public noncomputable section

namespace OAI.NumberTheory.Langlands.Place

variable {K L k : Type} [Field K] [NumberField K] [Field L] [NumberField L]
  [NontriviallyNormedField k] [LocalFld k]

private lemma ex (i : K →+* AlgClosure k) :
    ∃ v : Place K, ∀ x, v.abv x = ‖i x‖ := by
  obtain ⟨v, g, hg, h⟩ := Langlands.exists_extend_bar i
  exact ⟨v, fun x => by
    rw [← h, hg.norm_map_of_map_zero (map_zero _), norm_algebraMap]⟩

/-- Place associated to an embedding into the algebraic closure. -/
def ofEmb (i : K →+* AlgClosure k) : Place K :=
  (ex i).choose

lemma abv_ofEmb (i : K →+* AlgClosure k) (x) : (ofEmb i).abv x = ‖i x‖ :=
  (ex i).choose_spec x

lemma restrict_ofEmb (i : L →+* AlgClosure k) (f : K →+* L) :
    (ofEmb i).restrict f = ofEmb (i.comp f) :=
  ext fun x => by rw [abv_restrict, abv_ofEmb, abv_ofEmb, RingHom.comp_apply]

/-- Place associated to an embedding into a local field. -/
def ofLocal (i : K →+* k) : Place K :=
  ofEmb ((algebraMap k (AlgClosure k)).comp i)

lemma abv_ofLocal (i : K →+* k) (x) : (ofLocal i).abv x = ‖i x‖ := by
  rw [ofLocal, abv_ofEmb, RingHom.comp_apply, norm_algebraMap'']

lemma restrict_ofLocal (i : L →+* k) (f : K →+* L) :
    (ofLocal i).restrict f = ofLocal (i.comp f) := restrict_ofEmb ..

lemma ofLocal_comp (v : Place K) : ofLocal (algebraMap K v.Comp) = v :=
  ext fun x => by rw [abv_ofLocal, norm_algebraMap]

lemma ofEmb_finite [IsUltrametricDist k] (i : K →+* AlgClosure k) :
    ∃ v : FinPlace K, v.toPlace = ofEmb i ∧ v.p = resChar k := by
  obtain ⟨v, hv, g, hg, h⟩ := FinPlace.exists_extend_bar i
  exact ⟨v, ext (fun x => by
    rw [abv_ofEmb, ← h, hg.norm_map_of_map_zero (map_zero _), norm_algebraMap]), hv⟩

lemma ofLocal_finite [IsUltrametricDist k] (i : K →+* k) :
    ∃ v : FinPlace K, v.toPlace = ofLocal i ∧ v.p = resChar k :=
  ofEmb_finite _

end OAI.NumberTheory.Langlands.Place
