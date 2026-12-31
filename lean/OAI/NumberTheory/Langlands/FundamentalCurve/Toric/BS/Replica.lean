module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# Diluting noise by replication
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}
variable [NeutralTensor R]

namespace BS

def replica (F : BS A) : BS (A ⊗ᵣ A) :=
  (F ⊗ₛ (0 : BS A)).mid ((0 : BS A) ⊗ₛ F)

lemma replica_mean (F : BS A) : F.replica.mean = F.mean := by
  rw [replica, mean_mid, mean_tensor, mean_tensor, mean_zero]; ring

lemma replica_sq {F : BS A} (m : F.mean = 0) : F.replica.sq = F.sq/2 := by
  rw [replica, mid_eq, sq_scale _ (by norm_num), ← tensor_split, sq_tensor, m]; ring

lemma exists_small (P : ∀ A : Reg R, BS A → Prop)
    {F : BS A} (m : F.mean = 0) (p : P A F)
    (double : ∀ {A : Reg R} {G : BS A}, P A G → P _ G.replica)
    {ε : ℝ} (hε : 0 < ε) :
    ∃ B, ∃ G : BS B, P B G ∧ G.d 0 < ε := by
  let S : Set ℝ := {x | ∃ B, ∃ G : BS B, P B G ∧ G.mean = 0 ∧ x = G.sq}
  have ne : S.Nonempty := ⟨_, A, F, p, m, rfl⟩
  have bd : BddBelow S := ⟨0, by rintro _ ⟨_, G, _, _, rfl⟩; exact G.sq_nn⟩
  obtain ⟨_, ⟨B,G,g,u,rfl⟩,q⟩ := exists_lt_of_csInf_lt ne
    (show sInf S < sInf S + ε^2/3 from lt_add_of_pos_right _ (by positivity))
  have b : sInf S ≤ G.sq/2 :=
    csInf_le bd ⟨_, G.replica, double g, G.replica_mean.trans u, (replica_sq u).symm⟩
  refine ⟨B,G,g,?_⟩
  exact lt_of_pow_lt_pow_left₀ 2 hε.le (by rw [d_zero_sq]; nlinarith)

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
