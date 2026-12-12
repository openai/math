module

public import OAI.NumberTheory.Transcendence.Geo.Deligne.Density

/-! # Compactifying with finitely many maps -/
@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.SnPair

variable {K : Type} [Field K]

/-- Extra properties available for some models. -/
structure Nice (X : SNC K) : Prop where
  dominant : IsDominant X.j.hom
  finiteLabel : ∃ n, X.Label = Fin n
  irreducible (i : X.Label) : IsIrreducible ((X.D i).support : Set X.bar.X)

variable [CharZero K]

lemma Nice.hom_ext [ProjectiveInputs] {X Y : SNC K} (h : X.Nice) {f g : X ⟶ Y}
    (e : f.U = g.U) : f = g := by
  have := h.dominant
  have := ProjectiveInputs.smooth X.bar
  exact Hom.ext (SFT.Hom.ext <| ext_of_isDominant_of_isSeparated Y.bar.π
    (f.bar.over.trans g.bar.over.symm) X.j.hom (by rw [← f.comm_hom, ← g.comm_hom, e]))

variable [Resolution]

lemma exists_nice (X : SNC K) : ∃ (Y : SNC K) (a : Y ⟶ X), Y.Nice ∧ IsIso a.U := by
  have := IsProjective.isQuasiProjective X.bar.π
  obtain ⟨M, p, r⟩ := Resolution.resolve X.j.hom X.bar.π (by rw [X.j.over]; infer_instance)
  have := r.projective_comp inferInstance
  exact ⟨M.snPair (U := X.U) X.j.over,
    ⟨⟨p, r.over⟩, 𝟙 X.U, by rw [Category.id_comp]; exact SFT.Hom.ext r.comm.symm⟩,
    ⟨⟨M.dense⟩, ⟨M.n, rfl⟩, M.irreducible⟩,
    (inferInstance : IsIso (𝟙 X.U))⟩

variable [ProjectiveInputs]

/-- A smooth quasi-projective scheme with finitely many maps has a nice
compactification realizing those maps. -/
lemma compactify_maps (U : SchFT K) [Smooth U.π] [IsQuasiProjective U.π]
    {ι : Type*} [Finite ι] (Y : ι → SNC K) (f : ∀ i, U ⟶ (Y i).U) :
    ∃ (X : SNC K) (e : X.U ≅ U), X.Nice ∧
      ∀ i, ∃ g : X ⟶ Y i, g.U = e.hom ≫ f i := by
  classical
  have aux (s : Finset ι) : ∃ (X : SNC K) (e : X.U ≅ U),
      ∀ i ∈ s, ∃ g : X ⟶ Y i, g.U = e.hom ≫ f i := by
    induction s using Finset.induction_on with
    | empty =>
      obtain ⟨X, e, _⟩ := compactify U
      exact ⟨X, eqToIso e, by simp⟩
    | @insert i s _ ih =>
      obtain ⟨X, e, h⟩ := ih
      obtain ⟨W, a, b, _, hb, _⟩ := refine_pair (X := X) (Y := Y i) (e.hom ≫ f i)
      refine ⟨W, asIso a.U ≪≫ e, fun j hj => ?_⟩
      rcases Finset.mem_insert.mp hj with rfl|hj
      · exact ⟨b, by simp [hb]⟩
      · obtain ⟨g, hg⟩ := h j hj
        exact ⟨a ≫ g, by simp [hg]⟩
  let := Fintype.ofFinite ι
  obtain ⟨X, e, h⟩ := aux Finset.univ
  obtain ⟨W, a, hw, _⟩ := exists_nice X
  exact ⟨W, asIso a.U ≪≫ e, hw, fun i => by
    obtain ⟨g, hg⟩ := h i (Finset.mem_univ _)
    exact ⟨a ≫ g, by simp [hg]⟩⟩

end OAI.NumberTheory.Transcendence.SnPair
