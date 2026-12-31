module
public import OAI.NumberTheory.Langlands.PriceCost
import OAI.NumberTheory.Langlands.Price.Rank
import OAI.NumberTheory.Langlands.Price.D
import OAI.NumberTheory.Langlands.Price.Mass
import OAI.NumberTheory.Langlands.MassBasic
import OAI.NumberTheory.Langlands.MassSplit
import OAI.NumberTheory.Langlands.TriCat.TriBiprod

/-!
# Arrow costs and change at one end

Complements `Cost`: for two composable arrows, estimate first (or last) arrow
cost by composite cost plus the **signed difference** of endpoint masses.
-/

namespace OAI.NumberTheory.Langlands.Price
open CategoryTheory Limits

variable {C : TriCat.{0}} (P : Price C) {X Y Z : C}

private lemma mass_add_le {A B A' B' : C}
    (h : ∀ p : ℝ, P.D (p+1) A + P.D (p+1) B ≤ P.D (p+1) A' + P.D (p+1) B') :
    P.mass A + P.mass B ≤ P.mass A' + P.mass B' := by
  rw [← P.mass_biprod, ← P.mass_biprod]
  apply P.mass_le_of_r_le
  intro p
  have k := h (p-1)
  rw [sub_add_cancel] at k
  rw [P.r_biprod, P.r_biprod]
  simp_rw [P.r_eq]
  linarith [h p]

private lemma rk_for_cost (p : ℝ) (f : X ⟶ Y) :
    P.rk p f = P.D p X + P.D (p+1) Y - P.D (p+1) (C.coneObj f) :=
  P.rk_cone p (C.coneObj_tri f).choose_spec


public lemma cost_change_src (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.mass X + P.cost g ≤ P.mass Y + P.cost (f ≫ g) := by
  obtain ⟨A,s⟩ := C.exists_susp X
  obtain ⟨B,t⟩ := C.exists_susp Y
  rw [← P.mass_susp s, ← P.mass_susp t]
  apply P.mass_add_le
  intro p
  rw [P.D_susp s, P.D_susp t]
  have h := P.rk_comp_le_right p f g
  rw [P.rk_for_cost, P.rk_for_cost] at h
  linarith

public lemma cost_change_tgt (f : X ⟶ Y) (g : Y ⟶ Z) :
    P.mass Z + P.cost f ≤ P.mass Y + P.cost (f ≫ g) := by
  apply P.mass_add_le
  intro p
  have h := P.rk_comp_le_left p f g
  rw [P.rk_for_cost, P.rk_for_cost] at h
  linarith

end OAI.NumberTheory.Langlands.Price
