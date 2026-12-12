module

public import OAI.NumberTheory.Transcendence.Geo.Affine.Marked
import OAI.NumberTheory.Transcendence.Geo.Smooth.SNCBasic
import Mathlib.SetTheory.Cardinal.NatCard

/-! # Removing the markings by suspension
-/

@[expose] public section
noncomputable section

open CategoryTheory AlgebraicGeometry

namespace OAI.NumberTheory.Transcendence.TopAffine

open PairVertex Set

theorem PairInduction.assemblyStep :
    MarkedReduction → SuspensionModel → SuspensionTransfer → PairInduction := by
  intro reduce model transfer K _ _ s F _ st P hp hb
  apply reduce hp
  intro V ι D h
  induction hn : Nat.card ι using Nat.strong_induction_on generalizing V ι with
  | h n ih =>
    have : Finite ι := h.snc.finite
    cases isEmpty_or_nonempty ι with
    | inl hempty =>
      refine hb V ⟨h.snc.smooth, h.connected, h.affine, ⟨fun y => ?_⟩⟩
      have : V.i.hom y ∈ range V.i.hom := mem_range_self _
      simp [h.support] at this
    | inr hne =>
      obtain ⟨i⟩ := hne
      have := h.connected
      have := h.affine
      obtain ⟨S,E,ha,hc,hs,_,he⟩ := model s V.X D h.snc i
      let J := {j : ι // j ≠ i}
      have hj : Nat.card J < n := hn ▸ Finite.card_subtype_lt (fun e => e rfl)
      let B : Set V.X.X := ⋃ j : J, (D j.1).support
      refine transfer hp _ S B V.i V.n V.t ?_ ?_ ?_
      · exact isClosed_iUnion_of_finite (fun j : J => (D j.1).support.isClosed)
      · rw [h.support, SFT.closedImm_hom, Scheme.IdealSheafData.range_subschemeι]
        apply Subset.antisymm (iUnion_subset fun j => ?_) (union_subset
          (subset_iUnion _ i) (iUnion_subset fun j : J => subset_iUnion _ j.1))
        by_cases hji : j = i
        · subst j; exact subset_union_left
        · exact fun x hx => Or.inr (mem_iUnion.mpr ⟨⟨j,hji⟩, hx⟩)
      · intro R b _ hr
        refine ih _ hj (of b (V.n+1) (V.t+1)) (D := fun j : J => E j.1)
          ⟨ha, hc, hs.restrict Subtype.val_injective, ?_⟩ rfl
        refine hr.trans ?_
        unfold B
        rw [preimage_iUnion]
        exact iUnion_congr fun j => (he _ j.2).symm

end OAI.NumberTheory.Transcendence.TopAffine
