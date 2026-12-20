module
public import OAI.NumberTheory.ShaFiniteness.Section.Pencil

/-!
# Evaluation of products on a finite set of points
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.RankCircuits.EC Filter
open scoped Pointwise
open Function

variable {E : Geo} {m d : ℕ}

/-- Evaluating products from a spanning family. -/
lemma eval_pairs_span {S : Set (Pt → ℂ)}
    (hS : Submodule.span ℂ S = Sects E m d)
    (hd : 2 ≤ m^2*d) {ι : Type*} [Fintype ι]
    (P : ι → Pt) (hinj : Injective P)
    (hc : Fintype.card ι + 3 ≤ 2*(m^2*d)) :
    Submodule.span ℂ ((fun f => f ∘ P) '' (S * S)) = ⊤ := by
  classical
  let ev : (Pt → ℂ) →ₗ[ℂ] (ι → ℂ) :=
    { toFun := fun f => f ∘ P
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  change Submodule.span ℂ (ev '' _) = _
  rw [← Submodule.map_span, ← Submodule.span_mul_span,hS]
  apply top_unique
  rw [← (Pi.basisFun ℂ ι).span_eq, Submodule.span_le]
  rintro _ ⟨i,rfl⟩
  let s := (Finset.univ.erase i).image P
  have hp : P i ∉ s := by simp [s,hinj.eq_iff]
  have hs : s.card + 4 ≤ 2*(m^2*d) := by
    simp only [s, Finset.card_image_of_injective _ hinj, Finset.card_erase_of_mem
      (Finset.mem_univ _), Finset.card_univ]
    have := Fintype.card_pos_iff.mpr ⟨i⟩
    omega
  obtain ⟨f,hf,g,hg,he,hz⟩ := Sects.avoid_two E m d s _ hp hd hs
  refine ⟨_,Submodule.mul_mem_mul hf hg,?_⟩
  rw [Pi.basisFun_apply]
  funext j
  change (f*g) (P j) = _
  rw [Pi.single_apply]
  split
  · subst j; exact he
  · rename_i ne
    exact hz _ (Finset.mem_image_of_mem _ (by simp [ne]))

end OAI.NumberTheory.ShaFiniteness
