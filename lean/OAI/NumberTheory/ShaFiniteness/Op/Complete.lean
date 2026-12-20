module
public import OAI.NumberTheory.ShaFiniteness.Op.Basic

/-!
# Binary completion of square matrices
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.ShaFiniteness.Op.Short
open OAI.NumberTheory.RankCircuits NSA Growth

set_option synthInstance.maxSize 4096

open Matrix Module Classical

variable {K S : Type} [Field K] [Fintype S]

theorem exists_coords (V : Submodule K (S → K)) :
    ∃ I : Set S, Fintype.card I = finrank K V ∧
    ∀ x ∈ V, (∀ i ∈ I, x i = 0) → x = 0 := by
  let f : S → Module.Dual K V := fun i => (LinearMap.proj i).comp V.subtype
  obtain ⟨ι,a,ha,h,h'⟩ := exists_linearIndependent' K f
  let := Fintype.ofInjective a ha
  let g := LinearMap.pi (f ∘ a)
  have inj (x : V) (hx : g x = 0) : x = 0 := by
    have test (ℓ) (hl : ℓ ∈ Submodule.span K (Set.range (f ∘ a))) : ℓ x = 0 := by
      induction hl using Submodule.span_induction with
      | mem _ hm =>
        obtain ⟨i,rfl⟩ := hm
        exact congrFun hx i
      | zero => simp
      | add _ _ _ _ h k => simp [h,k]
      | smul _ _ _ h => simp [h]
    rw [h] at test
    ext i
    exact test (f i) (Submodule.subset_span (Set.mem_range_self i))
  refine ⟨Set.range a, ?_, fun x hx he => ?_⟩
  · rw [←@Nat.card_eq_fintype_card, ←Nat.card_congr (Equiv.ofInjective a ha), Nat.card_eq_fintype_card]
    apply le_antisymm
    · simpa [Subspace.dual_finrank_eq] using h'.fintype_card_le_finrank
    · simpa using g.finrank_le_finrank_of_injective (injective_iff_map_eq_zero g |>.mpr inj)
  · exact congrArg Subtype.val (inj ⟨x,hx⟩ (funext fun i => he _ (Set.mem_range_self i)))

/-- Completion by a partial permutation of unused columns into unused rows.
We state this with a column mask through which the correction factors. -/
theorem complete [DecidableEq S] (A : Matrix S S K) :
    ∃ (B : Matrix S S K) (p : S → Prop),
      let M : Matrix S S K := diagonal (fun i => if p i then 1 else 0)
      (∀ i j, B i j = 0 ∨ B i j = 1) ∧ B*M = B ∧ Function.Injective (A+B).mulVec ∧
        M.rank + A.rank = Fintype.card S := by
  obtain ⟨I,cI,testI⟩ := exists_coords A.mulVecLin.ker
  obtain ⟨J,cJ,testJ⟩ := exists_coords A.mulVecLin.range
  have card : Fintype.card I + Fintype.card J = Fintype.card S := by
    rw [cI,cJ,add_comm,LinearMap.finrank_range_add_finrank_ker,finrank_fintype_fun_eq_card]
  let e : ↥(Jᶜ) ≃ I := Fintype.equivOfCardEq (by rw [Fintype.card_compl_set, ←card]; omega)
  let B : Matrix S S K := .of fun i j =>
    if h : i ∈ Jᶜ then (if j = e ⟨i,h⟩ then 1 else 0) else 0
  refine ⟨B, (· ∈ I), fun i j => by simp only [B, of_apply]; split_ifs <;> simp,
    ?_, ?_, ?_⟩

  · ext i j
    simp only [mul_diagonal, B, of_apply]
    split
    · split
      · subst j; simp
      · simp
    · simp
  · apply (injective_iff_map_eq_zero (A+B).mulVecLin).mpr
    intro x hx
    change (A+B) *ᵥ x = 0 at hx
    rw [add_mulVec] at hx
    have ax : A *ᵥ x = 0 := by
      refine testJ _ ⟨x, rfl⟩ (fun i hi => ?_)
      have bi : (B *ᵥ x) i = 0 := by simp [B,mulVec,dotProduct,hi]
      simpa [bi] using congrFun hx i
    rw [ax, zero_add] at hx
    refine testI x ax (fun i hi => ?_)
    obtain ⟨⟨j,hj⟩,eq⟩ := e.surjective ⟨i,hi⟩
    simpa only [mulVec,dotProduct,B,of_apply,dite_eq_left hj,eq,ite_mul,one_mul,zero_mul,
      Finset.sum_ite_eq', Finset.mem_univ, ite_true, Pi.zero_apply] using congrFun hx j
  · rw [rank_diagonal]
    rw [cJ] at card
    simpa using! card

theorem exists_matrix (V : Set (S → K)) (hz : 0 ∈ V) :
    ∃ B : Matrix S S K, (∀ j, B.col j ∈ V) ∧ B.rank = finrank K (Submodule.span K V) := by
  obtain ⟨b,hb,h,li⟩ := exists_linearIndependent K V
  have := li.finite
  let := Fintype.ofFinite b
  have c : Fintype.card b ≤ Fintype.card S := by simpa using li.fintype_card_le_finrank
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le c
  let f := Function.extend e (fun x : b => (⟨x, hb x.property⟩ : V)) (fun _ => ⟨0,hz⟩)
  let B : Matrix S S K := .of fun i j => (f j).val i
  refine ⟨B, fun j => (f j).property, ?_⟩
  have : Submodule.span K (Set.range B.col) = Submodule.span K V := by
    apply le_antisymm
    · apply Submodule.span_mono; rintro _ ⟨j,rfl⟩; exact (f j).property
    · rw [←h]; apply Submodule.span_mono
      intro x hx
      refine ⟨e ⟨x,hx⟩, ?_⟩
      change (f _).val = _
      rw [show f _ = _ from e.injective.extend_apply _ _ ⟨x,hx⟩]
  rw [rank_eq_finrank_span_cols,this]

end OAI.NumberTheory.ShaFiniteness.Op.Short
