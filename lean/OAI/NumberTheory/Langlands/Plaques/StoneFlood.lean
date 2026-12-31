module

public import OAI.NumberTheory.Langlands.Plaques.WeightFD
public import OAI.NumberTheory.Langlands.Plaques.Stone

/-!
# Events and coarse–fine comparison on Stone labels

Sector plaque test sets used to activate measurements live on ordinary
labels; here we transfer the needed compatibility properties to their
extensions to Stone labels.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.Plaques

open Set MulOpposite
variable {J D : Type*} [Group J] [TopologicalSpace J] [MulAction Jᵐᵒᵖ D] (P : Plaques J D)

lemma extend_subset : Monotone P.extend :=
  fun _ _ e => closure_mono (image_mono e)

lemma extend_empty : P.extend ∅ = ∅ := by simp [extend]

lemma extend_iUnion {ι : Sort*} [Finite ι] (b : ι → Set D) :
    P.extend (⋃ i, b i) = ⋃ i, P.extend (b i) := by
  unfold extend
  rw [image_iUnion, closure_iUnion_of_finite]

lemma extend_disjoint {b c} (hb : b ∈ P.large) (hc : c ∈ P.large)
    (h : Disjoint b c) :
    Disjoint (P.extend b) (P.extend c) := by
  have hc' := (P.clopen_extend hb).inter (P.clopen_extend hc)
  rw [Set.disjoint_iff_inter_eq_empty, ← P.extend_preimage_diagram hc', preimage_inter,
      P.diagram_preimage_extend hb, P.diagram_preimage_extend hc, h.inter_eq, extend_empty]

variable [IsTopologicalGroup J]

lemma extend_smul (j : Jᵐᵒᵖ) (b : Set D) :
    P.extend ((j • ·) ⁻¹' b) = ((j • ·) ⁻¹' P.extend b) := by
  have e : P.diagram '' ((j • ·) ⁻¹' b) = (j • ·) ⁻¹' (P.diagram '' b) := by
    ext z
    constructor <;> rintro ⟨d,hd,rfl'⟩
    · subst z
      exact ⟨j • d, hd, P.diagram_smul ..⟩
    · exact ⟨j⁻¹ • d, by simpa, by simp [P.diagram_smul, rfl']⟩
  unfold extend
  rw [e]
  exact ((Homeomorph.smul j).preimage_closure _).symm

lemma extend_fixed {U : Subgroup J} {b} (h : Fixed U b) :
    Fixed U (P.extend b) := fun j hj => by rw [← P.extend_smul, h j hj]

lemma extend_independent {S : Set J} {b} (hb : b ∈ P.large) (h : Independent S b) :
    Independent S (P.extend b) := fun j hj => by
  rw [← P.extend_smul]
  exact P.extend_disjoint hb (P.trans hb j) (h j hj)

lemma extend_flood {U : Subgroup J} (hU : IsCompact (U : Set J)) (b : Set D) :
    P.extend (flood U b) = flood U (P.extend b) := by
  refine Subset.antisymm ?_ ?_
  · let f : J × P.Stone → P.Stone := fun x => (op x.1)⁻¹ • x.2
    have eq : flood U (P.extend b) = f '' ((U : Set J) ×ˢ P.extend b) := by
      ext z
      constructor
      · rintro ⟨j,hj,h⟩
        exact ⟨(j,op j • z), ⟨hj,h⟩, inv_smul_smul _ _⟩
      · rintro ⟨⟨j,z⟩, ⟨hj,h⟩, rfl⟩
        exact ⟨j,hj, by simpa only [f, smul_inv_smul] using h⟩
    have c : IsClosed (flood U (P.extend b)) := by
      rw [eq]
      have c : IsCompact (P.extend b) := isClosed_closure.isCompact
      exact ((hU.prod c).image (by unfold f; fun_prop)).isClosed
    refine closure_minimal ?_ c
    rintro _ ⟨d,⟨j,hj,h⟩,rfl⟩
    exact ⟨j,hj,subset_closure ⟨op j • d, h, P.diagram_smul ..⟩⟩
  · rintro z ⟨j,hj,h⟩
    have := P.extend_subset (show (op j • ·) ⁻¹' b ⊆ flood U b from fun d hd =>
      ⟨j,hj,hd⟩)
    rw [P.extend_smul] at this
    exact this h

end OAI.NumberTheory.Langlands.Plaques
