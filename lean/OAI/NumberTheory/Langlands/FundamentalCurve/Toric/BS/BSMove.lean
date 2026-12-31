module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Link
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSOps
import OAI.NumberTheory.Langlands.SbScoreCoherence

/-!
# Cabling action
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith
open scoped Ac Reg

variable {R : Arith} [Coherent R]
variable {A B C D : Reg R}

namespace BS

open Link

variable (F G : BS A) (e : Link A B)

lemma mv_seq (d : Link B C) : F.mv (e ≫ᵢ d) = (F.mv e).mv d := by
  apply ext
  rw [mv_s, mv_s, mv_s]
  exact e.iso.trans_score F.s d.iso

@[simp] lemma mv_refl : F.mv (refl A) = F := by
  apply ext; rw [mv_s]; exact IsoA.refl_score _

@[simp] lemma mv_symm : (F.mv e).mv e.symm = F := by rw [← mv_seq, seq_symm, mv_refl]
@[simp] lemma symm_mv (d : Link B A) : (F.mv d.symm).mv d = F := F.mv_symm _

lemma mv_eq {F : BS A} {G : BS B} {e : Link A B} :
    F.mv e = G ↔ F = G.mv e.symm :=
  ⟨fun h => by rw [← h, mv_symm], fun h => by rw [h, symm_mv]⟩

@[simp] lemma mv_zero : (0 : BS A).mv e = 0 := by
  apply ext; simp [mv_s, IsoA.score]

lemma mv_add : (F+G).mv e = F.mv e + G.mv e := by
  apply ext; simp only [add_s, mv_s, IsoA.score, RankHom.mapScore_add]

lemma mv_scale (r : ℝ) : (F.scale r).mv e = (F.mv e).scale r := by
  apply ext; simp only [scale_s, mv_s, IsoA.score, RankHom.mapScore_scale]

lemma mv_mix (t : ℝ) : (F.mix G t).mv e = (F.mv e).mix (G.mv e) t := by
  rw [mix, mv_add, mv_scale, mv_scale, mix]

lemma mv_mid : (F.mid G).mv e = (F.mv e).mid (G.mv e) := mv_mix ..

lemma mv_ind (x : A.Cut) : (ind x).mv e = ind (e.iso.hom.push x) := by
  apply ext; simp only [mv_s, ind_s, IsoA.score, RankHom.mapScore_ind]
  rfl

variable [NeutralTensor R] (H : BS B) (J : BS C) (K : BS D)

lemma mv_tensor (d : Link C D) :
    (F ⊗ₛ J).mv (e ⊗ᵢ d) = F.mv e ⊗ₛ J.mv d := by
  apply ext; simp only [mv_s, tensor_s]; exact Score.tensor_nat ..

lemma mv_before : (J ⊗ₛ F).mv (e.before C) = J ⊗ₛ F.mv e := by
  rw [before, mv_tensor, mv_refl]

lemma mv_after : (F ⊗ₛ J).mv (e.after C) = F.mv e ⊗ₛ J := by
  rw [after, mv_tensor, mv_refl]

lemma mv_braid : (F ⊗ₛ H).mv (braid A B) = H ⊗ₛ F := by
  apply ext; simp only [mv_s, tensor_s]; exact Score.tensor_comm ..

lemma mv_assoc :
    ((F ⊗ₛ H) ⊗ₛ J).mv (assoc A B C) = F ⊗ₛ H ⊗ₛ J := by
  apply ext; simp only [mv_s, tensor_s]; exact Score.tensor_assoc ..

lemma mv_unassoc :
    (F ⊗ₛ H ⊗ₛ J).mv (assoc A B C).symm = (F ⊗ₛ H) ⊗ₛ J :=
  mv_eq.mpr (mv_assoc ..).symm

lemma mv_swL :
    (F ⊗ₛ H ⊗ₛ J).mv (swL A B C) = H ⊗ₛ F ⊗ₛ J := by
  rw [swL, mv_seq, mv_unassoc, mv_seq, mv_after, mv_braid, mv_assoc]

lemma mv_swR :
    ((F ⊗ₛ H) ⊗ₛ J).mv (swR A B C) = (F ⊗ₛ J) ⊗ₛ H := by
  rw [swR, mv_seq, mv_assoc, mv_seq, mv_before, mv_braid, mv_unassoc]

lemma mv_weave :
    ((F ⊗ₛ H) ⊗ₛ J ⊗ₛ K).mv (weave A B C D) = (F ⊗ₛ J) ⊗ₛ H ⊗ₛ K := by
  rw [weave, mv_seq, mv_assoc, mv_seq, mv_before, mv_swL, mv_unassoc]

lemma mv_unitL :
    ((0 : BS 1) ⊗ₛ F).mv (unitL A) = F := by
  apply ext; simp only [mv_s, tensor_s, zero_s]; exact Score.tensor_lunit ..

lemma mv_unitR :
    (F ⊗ₛ (0 : BS 1)).mv (unitR A) = F := by
  apply ext; simp only [mv_s, tensor_s, zero_s]; exact Score.tensor_runit ..

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
