module

public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSCall
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.BS.BSIndep
import OAI.NumberTheory.Langlands.ScoreTensorGrid

/-!
# Naturality of calls under cabling and widening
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

lemma mv_sup : (F ⊔ G).mv e = F.mv e ⊔ G.mv e := by
  apply ext
  simp only [sup_s, mv_s, IsoA.score, RankHom.mapScore_sup]

lemma mv_addConst (t : ℝ) : (F.addConst t).mv e = (F.mv e).addConst t := by
  apply ext
  simp only [addConst_s, mv_s, IsoA.score, RankHom.mapScore_addConst]

lemma call_mv (t : ℝ) : (F.mv e).call (G.mv e) t = F.call G t := by
  rw [call, ← mv_addConst, ← mv_sup, mean_mv, mean_mv, call]

variable {ι : Type*} [Fintype ι] [Nonempty ι] (X Y : ι → BS A)

lemma roof_s :
    (roof X).s = Finset.univ.sup' Finset.univ_nonempty (fun i => (X i).s) :=
  Finset.apply_sup'_eq_sup'_comp _ s sup_s

lemma map_roof (f : BS A → BS B) (sup : ∀ x y, f (x ⊔ y) = f x ⊔ f y) :
    f (roof X) = roof (fun i => f (X i)) :=
  Finset.apply_sup'_eq_sup'_comp _ f sup

lemma mv_roof : (roof X).mv e = roof (fun i => (X i).mv e) :=
  map_roof X (·.mv e) (fun _ _ => mv_sup ..)

lemma roof_scale {r : ℝ} (hr : 0 ≤ r) :
    (roof X).scale r = roof (fun i => (X i).scale r) :=
  map_roof X (·.scale r) (fun _ _ => sup_scale _ _ hr)

lemma roof_mix_le (t : ℝ) :
    roof (fun i => (X i).mix (Y i) t) ≤ (roof X).mix (roof Y) t :=
  roof_le.mpr fun i => mix_le (le_roof X i) (le_roof Y i) t

variable [NeutralTensor R] (H : BS B)

lemma tensor_sup : H ⊗ₛ (F ⊔ G) = H ⊗ₛ F ⊔ H ⊗ₛ G := by
  apply ext
  simp only [sup_s, tensor_s, Score.tensor, IndepPair.tensor_sup_right]

lemma tensor_addConst (t : ℝ) :
    H ⊗ₛ F.addConst t = (H ⊗ₛ F).addConst t := by
  apply ext
  simp only [addConst_s, tensor_s, Score.tensor, IndepPair.tensor_addConst_right]

lemma call_tensor (t : ℝ) :
    (H ⊗ₛ F).call (H ⊗ₛ G) t = F.call G t := by
  rw [call, ← tensor_addConst, ← tensor_sup, mean_tensor, mean_tensor, call]
  ring

lemma tensor_roof : H ⊗ₛ roof X = roof (fun i => H ⊗ₛ X i) :=
  map_roof X (tensor H) (fun _ _ => tensor_sup ..)

end BS
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
