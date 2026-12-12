module

public import OAI.NumberTheory.Transcendence.Geo.SA.Topology
public import OAI.NumberTheory.Transcendence.Geo.SA.EffEnum
import OAI.NumberTheory.Transcendence.Eff.Finsets

/-! # Effective good covers

Calculate a finite good cover of a semialgebraic space (`esa.good_cover`).
Indeed, semialgebraic contractibility is semidecidable: we can
enumerate and test contraction data.
-/

public section

namespace OAI.NumberTheory.Transcendence.Effective
open Geo
open scoped unitInterval

namespace esa

variable [ESATheory]

@[effect] theorem unitInterval_space : Can (spaceData I) := by
  unfold unitInterval
  esa_eff

@[effect] theorem unitInterval_zero : Can (esaC (0 : I)) := by
  change Can (esaC (0 : ℝ))
  esa_eff

@[effect] theorem unitInterval_one : Can (esaC (1 : I)) := by
  change Can (esaC (1 : ℝ))
  esa_eff

@[effect] theorem semi_contractible :
    Can (ESPACE X, semi (SA.Contractible ∅ X)) := by
  eff_intro' X
  eff_semi_via ∃ (x : SAPoint X) (F : SAMap (I × X) X),
    Continuous F ∧ (∀ y, F (0,y) = y) ∧ ∀ y, F (1,y) = x.val
  · eff_apply can_semi_exists
    · eff
    eff_intro' x
    eff_apply can_semi_exists
    · eff
    eff_intro' F
    eff_apply can_semi_of_decide
    eff_apply decide
    esa_eff
  · constructor
    · rintro ⟨x,F,h⟩
      exact ⟨x,F,x.sa,F.sa,h⟩
    · rintro ⟨x,F,hx,hF,h⟩
      exact ⟨⟨x,hx⟩,⟨F,hF⟩,h⟩

@[effect] theorem semi_goodCover :
    Can (ESPACE X, ALL (ι : Type) [ERep ι], finData ι ⟶ₑ
      ALL U : ι → Set X, (INPUT i, esa (fun x => x ∈ U i)) ⟶ₑ
      semi (SA.GoodCover ∅ U)) := by
  eff_intro' X ι +hi U +hU
  eff_semi_via (∀ x, ∃ i, x ∈ U i) ∧ (∀ i, IsOpen (U i)) ∧
    ∀ s : Finset ι, s.Nonempty → (⋂ i ∈ s, U i).Nonempty →
      SA.Contractible ∅ (⋂ i ∈ s, U i : Set X)
  · eff_apply can_semi_and
    · eff_apply can_semi_of_decide
      eff_apply decide
      esa_eff
    eff_intro _
    eff_apply can_semi_and
    · esa_eff
    eff_intro _
    eff_apply can_semi_forall_finite
    · eff
    eff_intro' s
    eff_apply can_semi_imp
    · eff
    eff_intro' _
    eff_apply can_semi_imp
    · eff_apply can_semi_of_decide
      eff_apply decide
      esa_eff
    esa_eff
  · constructor
    · rintro ⟨hc,ho,h⟩
      refine ⟨hc,ho,fun i => ?_,h⟩
      have := hi.can.of_finData i
      esa_sa
    · exact fun h => ⟨h.cover,h.isOpen,h.good⟩

/-- Find a finite semialgebraic good cover. -/
theorem good_cover [SATopology] :
    Can (ESPACE X,
      FIND U : Σ n, Fin n → SAMap X Prop, SA.GoodCover ∅ (fun i => (U.2 i).asSet)) := by
  eff_intro' X
  eff_search
  · have : SASpace ∅ X := by esa_sa
    obtain ⟨n,U,h⟩ := SATopology.exists_good_cover ∅ X
    exact ⟨⟨n,fun i => ⟨_,h.sa i⟩⟩,h⟩
  · eff
  · esa_eff

end esa
end OAI.NumberTheory.Transcendence.Effective
