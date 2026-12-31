module

public import OAI.NumberTheory.Langlands.LatticeModifications.Twilight.Style
public import OAI.NumberTheory.Langlands.LatticeModifications.FieldSetup.Shares

/-!
# Shares at common unturned rig
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Twilight

open FieldSetup Supply Filter
variable {F : Type} [Field F] [NumberField F] {S : FieldSetup F}
    {p : Nat.Primes} {l : S.Scope p}


namespace Style

open Tori Scope

variable (s : Style S) (l) {I : Type}

lemma multiplier (i : I) : (s.rig l I).multiplier s.maple i = 1 := by
  have ha : (s.rig l I).assigned s.maple i = 1 := by
    funext j
    change (((s.maple.ink 1).packet j).map 1).getD 1 = _
    cases (s.maple.ink 1).packet j <;> rfl
  have hr : (s.rig l I).retune s.maple i = 0 := by
    change 0 - disp _ _ 0 = 0
    rw [disp_zero, sub_zero]
  rw [Rigging.multiplier, ha, map_one, mul_one, hr]
  funext j
  simp [gems]

lemma shares [Fit] {q} (m : S.Scope q) (ok : letI := m.action; m.geometry.OK)
    (ban : Finset Nat.Primes) (u : Filter I) :
    s.maple.Shares ban u (s.rig l I) (s.rig m I) := by
  refine s.maple.shares_of_safe ok (Z := fun _ => 1)
    (m.safe_bounded _ isCompact_singleton (.of_forall fun _ => rfl))
    (.of_forall fun _ => ?_) (.of_forall fun i => ?_)
  · exact ⟨.infinite (Classical.ofNonempty), fun _ e => (by cases e), by simp⟩
  · rw [s.multiplier, s.multiplier, one_mul]

end Style

end OAI.NumberTheory.Langlands.LatticeModifications.Twilight
