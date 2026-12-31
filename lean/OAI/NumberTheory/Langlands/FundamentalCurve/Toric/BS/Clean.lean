module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Ink
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BSFree
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSTrim
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep

/-!
# Simple and centered calculus
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS
variable {F G : BS A} {a b : ℝ}

lemma clean_zero : (0 : BS A).Clean := ⟨free_zero, simple_zero, mean_zero⟩

lemma Clean.mv (h : F.Clean) (e : Link A B) : (F.mv e).Clean :=
  ⟨h.free.mv e, h.simple.mv e, by rw [mean_mv, h.mean]⟩

lemma Clean.add (h : F.Clean) (k : G.Clean) : (F + G).Clean :=
  ⟨h.free.add k.free, h.simple.add k.simple, by rw [mean_add, h.mean, k.mean, add_zero]⟩

lemma Clean.scale (h : F.Clean) (ha : 0 ≤ a) : (F.scale a).Clean :=
  ⟨h.free.scale _, h.simple.scale _, by rw [mean_scale _ ha, h.mean, mul_zero]⟩

lemma Clean.mid (h : F.Clean) (k : G.Clean) : (F.mid G).Clean := by
  rw [mid_eq]; exact (h.add k).scale (by norm_num)

lemma capped_iff : F.Capped a ↔ cash (-a) ≤ F ∧ F ≤ cash a := range_iff

lemma capped_zero : (0 : BS A).Capped 0 := by simp [capped_iff]

lemma Capped.mono (h : F.Capped a) (hab : a ≤ b) : F.Capped b := by
  rw [capped_iff] at *
  exact ⟨(cash_mono (neg_le_neg hab)).trans h.1, h.2.trans (cash_mono hab)⟩

lemma Capped.mv (h : F.Capped a) (e : Link A B) : (F.mv e).Capped a := by
  rw [capped_iff] at *
  rw [← mv_cash e, ← mv_cash e a]
  exact ⟨mv_mono _ h.1, mv_mono _ h.2⟩

lemma cash_add_cash (a b : ℝ) : (cash a : BS A) + cash b = cash (a+b) := by
  rw [add_cash, cash_addConst]

lemma Capped.add (h : F.Capped a) (k : G.Capped b) : (F + G).Capped (a+b) := by
  rw [capped_iff] at *
  rw [neg_add, ← cash_add_cash, ← cash_add_cash]
  exact ⟨add_le_add h.1 k.1, add_le_add h.2 k.2⟩

lemma Capped.scale (h : F.Capped a) (hb : 0 ≤ b) : (F.scale b).Capped (b*a) := by
  rw [capped_iff] at *
  rw [← mul_neg, ← cash_scale hb, ← cash_scale hb]
  exact ⟨scale_le h.1 _, scale_le h.2 _⟩

lemma call_add (F G H : BS A) (t : ℝ) :
    (F+H).call (G+H) t ≤ F.call G t := by
  rw [call, call, ← addConst_add, mean_add]
  have h : (F.addConst t + H) ⊔ (G+H) ≤ (F.addConst t ⊔ G) + H :=
    sup_le (add_le_add le_sup_left le_rfl) (add_le_add le_sup_right le_rfl)
  have := mean_mono h
  rw [mean_add] at this
  linarith

lemma d_add (F G H : BS A) : (F+H).d (G+H) ≤ F.d G := by
  rw [← sq_le_sq₀ (d_nonneg ..) (d_nonneg ..), d_sq, d_sq, sq_add, sq_add]
  have h := add_pair F H (G+H)
  rw [pair_comm F, pair_comm H] at h
  unfold sq
  linarith [add_pair G H F, add_pair G H H, pair_comm F G, pair_comm F H]

variable [NeutralTensor R] {J : BS B}

lemma Clean.tensor (h : F.Clean) (k : J.Clean) : (F ⊗ₛ J).Clean :=
  ⟨h.free.tensor k.free, h.simple.tensor k.simple, by rw [mean_tensor, h.mean, k.mean, add_zero]⟩

lemma tensor_cash (F : BS A) (a : ℝ) :
    F ⊗ₛ (cash a : BS B) = (F ⊗ₛ 0).addConst a := by
  rw [← zero_addConst, tensor_addConst]

lemma Capped.zero_tensor (h : J.Capped a) : ((0 : BS A) ⊗ₛ J).Capped a := by
  rw [capped_iff] at *
  constructor
  · have := tensor_mono (le_refl (0 : BS A)) h.1
    rwa [tensor_cash, tensor_zero_zero, zero_addConst] at this
  · have := tensor_mono (le_refl (0 : BS A)) h.2
    rwa [tensor_cash, tensor_zero_zero, zero_addConst] at this

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
