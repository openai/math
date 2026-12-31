module

public import OAI.NumberTheory.Langlands.Sb.BoxPlusRank
public import OAI.NumberTheory.Langlands.FundamentalCurve.Var.Anchor
public import OAI.NumberTheory.Langlands.Finset.Direct

/-!
# Independent band union
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

open scoped Ac
variable {N : Ac.{0}} [Abel N] [Tensor N] [Measured N] [TensorMeasured N]
variable {M : ModeAlg} {D : Arc M N} {m n : Machine D.P} {E F : N}

namespace Plaid

open Langlands

variable {ι : Type} {s : Finset ι} {v : ι → Sb F}

omit [Tensor N] [Measured N] [TensorMeasured N] in
lemma independent {X : ι → N} (f : ∀ i, Mor (X i) F) (r : ∀ i, Mor F (X i))
    (h : ∀ i, f i ≫ₐ r i = aid _) (k : ∀ i j, i ≠ j → f i ≫ₐ r j = 0) :
    s.SupIndep fun i => (f i).range := by
  intro t _ i _ hi
  have le : (t.sup fun j => (f j).range) ≤ (r i).pull ⊥ := by
    refine Finset.sup_le fun j hj => ?_
    rw [← Mor.push_le_iff, ← Mor.range_seq, k j i (ne_of_mem_of_not_mem hj hi),
      Mor.range_zero]
  refine Disjoint.mono_right le (disjoint_iff.mpr ?_)
  rw [inf_comm, ← Mor.push_pull, ← Mor.seq_pull, h, Mor.aid_pull, Mor.push_bot]

lemma tensor_sup (a : Sb E) (s : Finset ι) (v : ι → Sb F) :
    a.tensor (s.sup v) = s.sup (fun i => a.tensor (v i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact Sb.tensor_bot ..
  | insert _ _ _ h => rw [Finset.sup_insert,Finset.sup_insert,Sb.tensor_sup,h]

lemma tensor_indep (a : Sb E) (h : s.SupIndep v) :
    s.SupIndep fun i => a.tensor (v i) := by
  refine Finset.supIndep_of_sum_le_rk_sup (Sb.rk_bot _) ?_
  rw [← tensor_sup,Sb.rk_tensor,h.rk_sup (Sb.rk_bot _),Finset.mul_sum]
  exact Finset.sum_le_sum (fun _ _ => (Sb.rk_tensor ..).le)

lemma tensor_meet (a : Sb E) (h : s.SupIndep v) {u : ι → Sb (E ⊗ₒ F)}
    (le : ∀ i ∈ s, u i ≤ Sb.tensor ⊤ (v i)) :
    a.tensor ⊤ ⊓ s.sup u = s.sup fun i => a.tensor ⊤ ⊓ u i := by
  have l : s.sup u ≤ Sb.tensor ⊤ (s.sup v) := by rw [tensor_sup]; exact Finset.sup_mono_fun le
  rw [← inf_eq_right.mpr l, ← inf_assoc, ← Spool.box_inf,inf_top_eq,top_inf_eq,
    tensor_sup,(tensor_indep ⊤ h).inf_sup_sup (fun _ _ => Sb.tensor_mono le_top le_rfl) le]
  refine Finset.sup_congr rfl fun i hi => ?_
  rw [← inf_eq_right.mpr (le i hi), ← inf_assoc, ← Spool.box_inf, inf_top_eq, inf_idem,
    ← inf_assoc, ← Spool.box_inf, inf_top_eq,top_inf_eq]

end Plaid

variable {ι : Type}

lemma plaid_apply (s : Finset ι) (T : ι → Rule m E) (i : m.Emb n) :
    (s.sup T) _ i = s.sup (fun j => T j _ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ _ h => rw [Finset.sup_insert,Finset.sup_insert,← h]; rfl

lemma tote_sup {X Y Z : N} (e : IsoA (X ⊗ₒ Y) Z)
    (s : Finset ι) (p : ι → Sb (X ⊗ₒ E)) :
    tote e ⊤ (s.sup p) = s.sup (fun j => tote e ⊤ (p j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact tote.bot_eq ..
  | insert _ _ _ h =>
    rw [Finset.sup_insert,Finset.sup_insert,← h,tote,Sb.sup_tensor,Mor.push_sup]; rfl

lemma Arc.Anchored.union (s : Finset ι) (T : ι → Rule m E)
    (v : ι → Sb E)
    (ht : ∀ j, D.Anchored (T j))
    (ind : s.SupIndep v)
    (le : ∀ j n (i : m.Emb n), T j n i ≤ Sb.tensor ⊤ (v j)) :
    D.Anchored (s.sup T) where
  formula := by
    classical
    clear ind
    induction s using Finset.induction_on with
    | empty => exact Rule.Template.bot
    | insert j s _ h => rw [Finset.sup_insert]; exact (ht j).formula.sup h
  extra {n} i c away := by
    rw [plaid_apply,plaid_apply,tote_sup,Plaid.tensor_meet _ ind]
    · exact Finset.sup_congr rfl (fun j _ => (ht j).extra i c away)
    · intro j _
      refine le_trans (b := tote (n.onTake c) ⊤ (Sb.tensor ⊤ (v j))) ?_ ?_
      · exact Mor.push_mono _ (Sb.tensor_mono (le ..) le_rfl)
      · rw [tote.tensor_eq]; exact Sb.tensor_mono le_top le_rfl

end OAI.NumberTheory.Langlands.FundamentalCurve.Var
