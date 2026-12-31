module

public import OAI.NumberTheory.Langlands.FRep.Labels

/-!
# Period invariants under surjective re-indexing

For free changes of the acting group in period statements.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

namespace OAI.NumberTheory.Langlands

variable {p : ℕ} [Fact p.Prime]
variable {G H : Type} [Group G] [Group H]
variable {j : H →* G} (hj : Function.Surjective j)
include hj

theorem fixedBase_comp_of_surjective (i : G →* Gp p) :
    fixedBase (i.comp j) = fixedBase i := by
  have e : (i.comp j).range = i.range := by
    ext a
    exact (hj.exists (p := fun g => i g = a)).symm
  rw [fixedBase, fixedBase, e]

namespace FRep

variable {E : Type} [Field E]

theorem periods_comp_of_surjective {k A : Type} [Field k] [Algebra k E]
    [AddCommGroup A] [Module k A] (X : FRep E G) (σ : Representation k G A) :
    (X.comp j).periods (σ.comp j) = X.periods σ := by
  refine Submodule.ext fun x => ?_
  exact (hj.forall (p := fun g => X.diag σ g x = x)).symm

theorem admissible_comp_of_surjective {k A : Type} [Field k] [Algebra k E]
    [CommRing A] [Algebra k A] (X : FRep E G) (σ : Representation k G A) :
    (X.comp j).Admissible (σ.comp j) ↔ X.Admissible σ := by
  rw [Admissible, periods_comp_of_surjective hj]
  rfl

variable [Algebra ℚ_[p] E] [PeriodRings] (X : FRep E G) (i : G →* Gp p)

theorem DRAdmissible_comp_of_surjective :
    (X.comp j).DRAdmissible (i.comp j) ↔ X.DRAdmissible i :=
  admissible_comp_of_surjective hj X (BdR.rep i)

theorem DdR_comp_of_surjective :
    (X.comp j).DdR (i.comp j) = X.DdR i :=
  periods_comp_of_surjective hj X (BdR.rep i)

theorem range_htLabels_comp_of_surjective :
    Set.range ((X.comp j).htLabels (i.comp j)) = Set.range (X.htLabels i) := by
  unfold htLabels dimDdRFil DdRFiber DdRFil
  rw [fixedBase_comp_of_surjective hj, DdR_comp_of_surjective hj]
  rfl

end FRep
end OAI.NumberTheory.Langlands
