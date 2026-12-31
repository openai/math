module

public import OAI.NumberTheory.Langlands.Param.IndDefs
public import OAI.NumberTheory.Langlands.ContinuousMonoidHom
import OAI.NumberTheory.Langlands.ParamInd
import OAI.NumberTheory.Langlands.FRep.NoSmall
import OAI.NumberTheory.Langlands.ParamRestriction

/-!
# Brauer induction criterion on parameters
-/

@[expose] public section

open Function

namespace OAI.NumberTheory.Langlands.Param

open Langlands

def BrauerCriterion (G : Type*) [Group G] [TopologicalSpace G] : Prop :=
  ∀ Q : Param G → Prop,
    Q 0 →
    (∀ A B, Q B → (Q (A + B) ↔ Q A)) →
    (∀ H : Subgroup G, IsOpen (H : Set G) → ∀ χ : H →ₜ* ℂˣ,
      Q ((lineUnit χ).ind H.subtypeₜ)) →
    ∀ P, Q P

universe u

class FiniteBrauer : Prop where
  criterion (G : Type u) [Group G] [TopologicalSpace G] [DiscreteTopology G] [Finite G] :
    BrauerCriterion G

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G]

lemma goodInd_subtype (H : Subgroup G) (h : IsOpen (H : Set G)) :
    GoodInd H.subtypeₜ := by
  refine ⟨h.isOpenEmbedding_subtypeVal, ?_⟩
  change H.subtype.range.FiniteIndex
  rw [Subgroup.range_subtype]
  exact Subgroup.finiteIndex_iff_finite_quotient.mpr (H.quotient_finite_of_isOpen h)

lemma of_factor
    (Q : Param G → Prop)
    (hz : Q 0)
    (ha : ∀ A B, Q B → (Q (A + B) ↔ Q A))
    (hi : ∀ H : Subgroup G, IsOpen (H : Set G) → ∀ χ : H →ₜ* ℂˣ,
      Q ((lineUnit χ).ind H.subtypeₜ))
    {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K] [CompactSpace K]
    (hk : BrauerCriterion K)
    (f : G →ₜ* K) (hf : Surjective f)
    (P : Param K) : Q (P.comp f) := by
  refine hk (fun P ↦ Q (P.comp f)) (by simpa) (fun _ _ h ↦ by rw [comp_add]; exact ha _ _ h)
    ?_ P
  intro H ho χ
  let S := H.comap f.toMonoidHom
  have hs : IsOpen (S : Set G) := ho.preimage f.continuous
  let a : S →ₜ* H := (f.comp S.subtypeₜ).codRestrict H (fun x ↦ x.property)
  rw [ind_restrict _ (a := a) (goodInd_subtype H ho) (goodInd_subtype S hs) 1]
  · convert hi S hs (χ.comp a) using 2
    ext
    simp
  · intro x; rw [mul_one, one_mul]; rfl
  · intro z
    obtain ⟨x,rfl⟩ := hf z
    exact ⟨x,1, by simp⟩
  · intro t h e
    rw [one_mul, mul_one] at e
    exact ⟨⟨t,show f t ∈ H by rw [e]; exact h.property⟩, rfl, Subtype.ext e⟩

theorem profiniteBrauer [FiniteBrauer.{u}] [TotallyDisconnectedSpace G] :
    BrauerCriterion G := by
  intro Q hz ha hi P
  let N := P.rep.ρ.ker
  have ho : IsOpen (N : Set G) := P.isContinuous_rep.openKer
  have := QuotientGroup.discreteTopology_iff.mpr ho
  have := N.quotient_finite_of_isOpen ho
  let f : G →ₜ* G ⧸ N :=
    ⟨QuotientGroup.mk' N, (QuotientGroup.isQuotientMap_mk N).continuous⟩
  have hf : Topology.IsQuotientMap f := QuotientGroup.isQuotientMap_mk N
  have ht : P.TrivialOn f.toMonoidHom.ker := by
    change (QuotientGroup.mk' N).ker ≤ N
    simp
  rw [← P.comp_desc f hf ht]
  exact of_factor Q hz ha hi (FiniteBrauer.criterion _) f hf.surjective _

end OAI.NumberTheory.Langlands.Param
