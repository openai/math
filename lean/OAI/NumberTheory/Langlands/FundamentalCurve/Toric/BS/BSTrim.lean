module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSConst
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRoof
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSRank
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSMove
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Independence, trimming and displacement
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS
variable (F G : BS A) (e : Link A B)

lemma mv_mono {F G : BS A} (h : F ≤ G) : F.mv e ≤ G.mv e := by
  rw [← sup_eq_right, ← mv_sup, sup_eq_right.mpr h]

lemma mv_inf : (F ⊓ G).mv e = F.mv e ⊓ G.mv e := by
  apply ext
  simp only [inf_s, mv_s, IsoA.score, RankHom.mapScore_inf]

lemma mv_cash (t : ℝ) : (cash t).mv e = cash t := by
  rw [← zero_addConst, mv_addConst, mv_zero, zero_addConst]

lemma d₁_addConst (t : ℝ) : (F.addConst t).d₁ (G.addConst t) = F.d₁ G := by
  simp only [d₁_call, call, addConst_zero, ← sup_addConst, mean_addConst]
  ring

variable [NeutralTensor R] (H : BS B)

lemma tensor_inf : H ⊗ₛ (F ⊓ G) = H ⊗ₛ F ⊓ H ⊗ₛ G := by
  apply ext
  simp only [inf_s, tensor_s, Score.tensor, IndepPair.tensor_inf_right]

lemma addConst_tensor (t : ℝ) :
    F.addConst t ⊗ₛ H = (F ⊗ₛ H).addConst t := by
  rw [← mv_braid, tensor_addConst, mv_addConst, mv_braid]

lemma d₁_tensor : (H ⊗ₛ F).d₁ (H ⊗ₛ G) = F.d₁ G := by simp only [d₁_call, call_tensor]

lemma call_tensor_left (t : ℝ) : (F ⊗ₛ H).call (G ⊗ₛ H) t = F.call G t := by
  rw [← call_mv _ _ (Link.braid ..), mv_braid, mv_braid, call_tensor]

lemma d₁_tensor_left : (F ⊗ₛ H).d₁ (G ⊗ₛ H) = F.d₁ G := by
  simp only [d₁_call, call_tensor_left]

omit [NeutralTensor R] in
lemma d₁_scale {r : ℝ} (hr : 0 ≤ r) :
    (F.scale r).d₁ (G.scale r) = r * F.d₁ G := by
  rw [d₁_call, d₁_call, mul_add, ← call_scale F G hr, ← call_scale G F hr, mul_zero]

omit [NeutralTensor R] in
lemma movement_le (f : Link A A) :
    F.d₁ (F.mv f) ≤ G.d₁ (G.mv f) + 2 * F.d₁ G := by
  linarith [F.d₁_triangle G (F.mv f), G.d₁_triangle (G.mv f) (F.mv f),
    G.d₁_mv F f, G.d₁_comm F]

lemma tensor_mono {F G : BS A} {H K : BS B} (h : F ≤ G) (k : H ≤ K) :
    F ⊗ₛ H ≤ G ⊗ₛ K := by
  trans G ⊗ₛ H
  · rw [← mv_braid, ← mv_braid H G]
    apply mv_mono
    rw [← sup_eq_right, ← tensor_sup, sup_eq_right.mpr h]
  · rw [← sup_eq_right, ← tensor_sup, sup_eq_right.mpr k]


lemma trim (e : Link (B ⊗ᵣ A) (B ⊗ᵣ A))
    (h : (H ⊗ₛ 0).mv e = H ⊗ₛ 0) (a b t : ℝ) :
    let X := H ⊗ₛ (F.addConst t).clip a b
    X.d₁ (X.mv e) ≤ (H ⊗ₛ F).d₁ ((H ⊗ₛ F).mv e) := by
  dsimp only
  rw [clip, tensor_sup, tensor_inf, ← zero_addConst, ← zero_addConst,
    tensor_addConst, tensor_addConst, tensor_addConst, mv_sup, mv_inf,
    mv_addConst, mv_addConst, mv_addConst, h]
  exact (d₁_sup ..).trans ((d₁_inf ..).trans_eq (d₁_addConst ..))

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
