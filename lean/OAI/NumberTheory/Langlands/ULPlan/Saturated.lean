module

public import OAI.NumberTheory.Langlands.AF.SaturatedEmbedding
public import OAI.NumberTheory.Langlands.ULPlan.Family

/-!
# Saturated embeddings for measured ultralimits
-/

public section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped ENNReal Topology

universe u v w

variable {I : Type u} {U : UFrame I}
    {C : I → Ac.{v}} [∀ i, Abel (C i)] {D : I → Ac.{w}} [∀ i, Abel (D i)]
    (P : ULPlan U C) (Q : ULPlan U D)
    (F : ∀ i, AF (C i) (D i))

theorem pass_ranked [P.FiniteMass] [∀ i, Measured (D i)]
    (hex : ∀ i, (F i).Exact)
    (hw : ∀ i X, (len _).en (F i X) = P.weight i X) :
    P.PassFamily (U.ranked D) (fun i ↦ i) F := by
  refine P.pass_family _ _ _ tendsto_id (fun x hx ↦ ?_) (.of_forall hex) (.of_forall hw)
  rw [U.ranked_ok_iff, mass]
  simp only [UFrame.ranked_weight, hw]
  exact P.mass_ne_top hx

variable [Serre.Available.{max u v}] [Serre.Available.{max u w}]

theorem send_saturated (h : P.PassFamily Q (fun i ↦ i) F)
    (hF : ∀ i, (F i).SaturatedEmbedding) :
    (P.sendFamily Q (fun i ↦ i) F h).SaturatedEmbedding where
  exact := P.send_exact Q _ h
  faithful := P.send_faithful Q _ h
  sub_surj X S := by
    obtain ⟨t, rfl⟩ := Q.sub_surjective _ S
    choose s e using fun i ↦ (hF i).sub_surj (X.rep i) (t i)
    refine ⟨P.sub X s, ?_⟩
    rw [P.sendFamily_sub]
    exact Q.sub_congr _ e

end OAI.NumberTheory.Langlands.ULPlan
