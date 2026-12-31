module

public import OAI.NumberTheory.Langlands.ULPlan.Seq
import OAI.NumberTheory.Langlands.AFBasic

/-! # Subobjects in the admissible-sequence category -/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.ULPlan

open Filter
open scoped Ac ENNReal Topology

universe u v

variable {I : Type u} {U : UFrame I} {C : I → Ac.{v}} [∀ i, Abel (C i)]
variable (P : ULPlan U C)

variable {X : P.Seq}

theorem seq_le_iff (S T : Sb X) :
    S ≤ T ↔ ∀ i, (P.eval i).sub S ≤ (P.eval i).sub T := by
  refine ⟨fun h i => (P.eval i).sub_mono h, fun h => ?_⟩
  rw [← S.range_incl, ← T.ker_proj, Mor.range_le_ker_iff]
  apply P.seqMor_ext
  intro i
  rw [AF.map_seq, AF.map_zero, ← Mor.range_le_ker_iff]
  exact (h i).trans ((P.eval i).sub_le_ker_proj _)

theorem seq_sb_ext {S T : Sb X}
    (h : ∀ i, (P.eval i).sub S = (P.eval i).sub T) : S = T :=
  le_antisymm ((P.seq_le_iff ..).mpr fun i => (h i).le)
    ((P.seq_le_iff ..).mpr fun i => (h i).ge)

theorem seq_sub_surjective (X : P.Seq) (s : ∀ i, Sb (P.eval i X)) :
    ∃ S : Sb X, ∀ i, (P.eval i).sub S = s i := by
  let Y := P.seqObj (fun i => (s i).obj)
    (P.ok_monic (fun i => (s i).incl) (fun i => (s i).incl_monic) (P.ok_eval X))
  refine ⟨(P.seqMor Y X (fun i => (s i).incl)).range, fun i => ?_⟩
  rw [(P.eval_exact i).sub_range]
  exact (s i).range_incl

/-- Subobjects in the sequence category are precisely sequences of subobjects. -/
def seqSub (X : P.Seq) : (∀ i, Sb (P.eval i X)) ≃o Sb X :=
  OrderIso.symm
    { Equiv.ofBijective (fun S : Sb X => fun i => (P.eval i).sub S) ⟨
        fun _ _ h => P.seq_sb_ext (congrFun h), by
          intro s
          obtain ⟨S, h⟩ := seq_sub_surjective P X s
          exact ⟨S, funext h⟩⟩ with
      map_rel_iff' := (P.seq_le_iff _ _).symm }

@[simp] theorem eval_seqSub (X : P.Seq) (s : ∀ i, Sb (P.eval i X)) (i : I) :
    (P.eval i).sub (P.seqSub X s) = s i :=
  congrFun ((P.seqSub X).symm_apply_apply s) i

@[simp] theorem seqSub_eval (S : Sb X) :
    P.seqSub X (fun i => (P.eval i).sub S) = S :=
  (P.seqSub X).apply_symm_apply S

end OAI.NumberTheory.Langlands.ULPlan
