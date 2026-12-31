module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.TaxKit.Tax
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.Replica
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree

/-!
# Removing spectator noise
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace TaxKit

open BS Link

variable [NeutralTensor R] {v : R.Place} {T : ℝ} [v.canSpec.Good] (k : TaxKit v T)
include k

lemma mix {F G : BS A} (h : Joint v T A.b F.s G.s) {t : ℝ}
    (ht : t ∈ Set.Icc (0:ℝ) 1) :
    (F.mix G t).tax v T ≤ (1-t) * F.tax v T + t * G.tax v T := by
  rw [← k.scale _ (sub_nonneg.mpr ht.2), ← k.scale _ ht.1]
  exact k.add (h.scale _ _)

omit [v.canSpec.Good] in
lemma trail (F : BS A) (B : Reg R) :
    (F ⊗ₛ (0 : BS B)).tax v T = F.tax v T := by
  rw [← k.mv _ (braid A B), mv_braid, k.pad]

omit k in
lemma joint_cross (F : BS A) (G : BS B) :
    Joint v T (A ⊗ᵣ B).b (F ⊗ₛ (0 : BS B)).s ((0 : BS A) ⊗ₛ G).s := by
  intro t u
  rw [ge_tensor_zero, ge_zero_tensor]
  exact (ExactJoin.of_le le_top).tensor (ExactJoin.of_le le_top).symm

lemma tensor (F : BS A) (G : BS B) :
    (F ⊗ₛ G).tax v T ≤ F.tax v T + G.tax v T := by
  rw [tensor_split, ← k.trail F B, ← k.pad G A]
  exact k.add (joint_cross _ _)

omit k in
lemma joint_ind {F G : BS A} (h : Joint v T A.b F.s G.s) (X : B.Cut) :
    Joint v T (A ⊗ᵣ B).b (F ⊗ₛ BS.ind X).s (G ⊗ₛ BS.ind X).s := by
  rw [← BS.scale_one (BS.ind X), tensor_s, tensor_s, scale_s, ind_s]
  exact h.tensor_ind X zero_le_one zero_le_one

lemma replica (F : BS A) (X : B.Cut) :
    (F.replica ⊗ₛ BS.ind X).tax v T ≤ (F ⊗ₛ BS.ind X).tax v T := by
  have h := k.mix (joint_ind (joint_cross F F) X)
    (t := 1/2) (by constructor <;> norm_num)
  change (BS.mid _ _).tax _ _ ≤ _ at h
  rw [tensor_mid, mid_self,
    ← k.mv ((F ⊗ₛ _) ⊗ₛ _) ((braid A A).after B), mv_after, mv_braid,
    ← k.mv (((0 : BS A) ⊗ₛ F) ⊗ₛ BS.ind X) (assoc A A B), mv_assoc, k.pad] at h
  refine h.trans_eq ?_
  ring

lemma remove {F : BS A} (m : F.mean = 0) (X : B.Cut) :
    (BS.ind X).tax v T ≤ (F ⊗ₛ BS.ind X).tax v T := by
  apply le_of_forall_pos_le_add
  intro ε e
  obtain ⟨C,G,g,d⟩ := BS.exists_small
    (fun _ G => (G ⊗ₛ BS.ind X).tax v T ≤ (F ⊗ₛ BS.ind X).tax v T)
    m le_rfl (fun h => (k.replica ..).trans h) e
  have z := (k.lip ((0 : BS C) ⊗ₛ BS.ind X) (G ⊗ₛ BS.ind X)).trans (BS.d₁_le ..)
  rw [k.pad, d_tensL, d_comm] at z
  linarith

end TaxKit
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
