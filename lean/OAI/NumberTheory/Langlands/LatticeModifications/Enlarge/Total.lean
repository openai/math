module

public import OAI.NumberTheory.Langlands.ULPlan.Total
import OAI.NumberTheory.Langlands.ULPlan.Eventually

/-!
# Total maps even with a fallback object
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Enlarge

open scoped Ac
open Filter

variable {I : Type} {U : UFrame I} {C : I → Ac.{0}} [∀ i, Abel (C i)]
  (P : ULPlan U C) [Serre.Available.{0}]
  {X Y Z : ∀ i, C i}

private theorem skipped {X} (h : ¬ P.ok X) : aid (P.totalObj X) = 0 := by
  rw [ULPlan.totalObj, dite_eq_right h]
  exact Mor.aid_zero _

private theorem all_from (h : ¬ P.ok X) {D} (f g : Mor (P.totalObj X) D) : f = g := by
  rw [← Mor.aid_seq f, ← Mor.aid_seq g, skipped P h]
  simp

private theorem all_to (h : ¬ P.ok X) {D} (f g : Mor D (P.totalObj X)) : f = g := by
  rw [← Mor.seq_aid f, ← Mor.seq_aid g, skipped P h]
  simp

theorem total_id (X) : P.totalMap X X (fun _ => aid _) = aid (P.totalObj X) := by
  by_cases h : P.ok X
  · apply (P.totalIso _ h).hom_monic.cancel.mp
    erw [Mor.aid_seq, P.totalMap_hom _ _ h, P.map_aid (P.obj X h), Mor.seq_aid]
  · exact all_from P h _ _

theorem total_seq (f : ∀ i, Mor (X i) (Y i)) (g : ∀ i, Mor (Y i) (Z i))
    (h : P.ok X → P.ok Z → P.ok Y) :
    P.totalMap X Y f ≫ₐ P.totalMap Y Z g =
      P.totalMap X Z (fun i => f i ≫ₐ g i) := by
  by_cases a : P.ok X
  · by_cases b : P.ok Z
    · apply (P.totalIso _ b).hom_monic.cancel.mp
      rw [Mor.seq_assoc, P.totalMap_hom _ _ (h a b), P.totalMap_hom _ _ a,
        ← Mor.seq_assoc, P.totalMap_hom _ _ a, Mor.seq_assoc, ← P.map_seq]
    · exact all_to P b _ _
  · exact all_from P a _ _

theorem total_congr {f g : ∀ i, Mor (X i) (Y i)} (h : ∀ᶠ i in U.f, f i = g i) :
    P.totalMap X Y f = P.totalMap X Y g := by
  by_cases a : P.ok X
  · by_cases b : P.ok Y
    · apply (P.totalIso _ b).hom_monic.cancel.mp
      rw [P.totalMap_hom _ _ a, P.totalMap_hom _ _ a, P.map_congr_ae _ _ h]
    · exact all_to P b _ _
  · exact all_from P a _ _

end OAI.NumberTheory.Langlands.LatticeModifications.Enlarge
