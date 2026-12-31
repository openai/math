module

public import OAI.NumberTheory.Langlands.BiproductWidth
public import OAI.NumberTheory.Langlands.IsoA.MapFlag
public import OAI.NumberTheory.Langlands.AbelRat
import OAI.NumberTheory.Langlands.Score.PairLayer
import OAI.NumberTheory.Langlands.Score.GapIntegral
import OAI.NumberTheory.Langlands.Score.ScoreBounds
import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Width on signs is L¹ movement

The intersection of a cut and its sign-twist splits into positive and
negative parts. Integrate the resulting distance formula over flag levels.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands

open _root_.MeasureTheory

section

open Score

variable {L : Type*} [CompleteLattice L] [Ranked L] [CutOK L] {F G : Score L}

theorem Score.pair_addConst_bd (hf : F.L1) (hg : G.Bounded) (t : ℝ) :
    F.pair (G.addConst t) = F.pair G + F.mean * t := by
  have r := F.realizes_fst G
  have s := F.realizes_snd G
  rw [r.pair (s.addConst t), r.pair s, r.mean, ← integral_mul_const]
  simp_rw [mul_add]
  exact integral_add (r.integrable_mul_right s hf hg) ((r.l1_iff.mp hf).mul_const t)

private theorem pair_bit (hf : F.L1) (x : L) :
    F.pair (((ind x).scale 2).addConst (-1)) = 2 * F.pair (ind x) - F.mean := by
  rw [Score.pair_addConst_bd hf (((inRange_ind x).scale' 2).bounded), pair_scale _ _ zero_le_two]
  ring

end

open bipro Sb Score

variable {C : Ac} [Abel C] {I : Type*} [Finite I] {X : I → C}
  (s : Set I) [DecidablePred (· ∈ s)] (e : IsoA (bipro X) (bipro X))

section

variable (he : ∀ i x, proj X i (e.hom x) = if i ∈ s then proj X i x else -proj X i x)
include he

private theorem split_cut [QLinear C] (U : Sb (bipro X)) :
    U ⊓ e.sub U = (face X s ⊓ U) ⊔ (face X sᶜ ⊓ U) := by
  let V := (face X s ⊓ U) ⊔ (face X sᶜ ⊓ U)
  apply le_antisymm
  · intro x hx
    obtain ⟨hx', y, hy, h⟩ := hx
    have a : x + y ∈ face X s := by
      apply mem_face.mpr
      intro i hi
      rw [Mor.map_add, ← h, he, ite_eq_right hi, neg_add_cancel]
    have b : x - y ∈ face X sᶜ := by
      apply mem_face.mpr
      intro i hi
      rw [Mor.map_sub, ← h, he, ite_eq_left (show i ∈ s by simpa using hi), sub_self]
    have v : (2:ℚ) • x ∈ V :=
      ⟨_, ⟨a, U.add_mem hx' hy⟩, _, ⟨b, U.sub_mem hx' hy⟩, by rw [two_smul]; abel⟩
    have w := V.qsmul_mem (2:ℚ)⁻¹ v
    rw [inv_smul_smul₀ (by norm_num : (2:ℚ) ≠ 0)] at w
    exact w
  apply sup_le
  · rintro x ⟨hx, hu⟩
    refine ⟨hu, x, hu, el_ext ?_⟩
    intro i
    rw [he]; split
    · rfl
    · rename_i h; rw [mem_face.mp hx i h, neg_zero]
  · rintro x ⟨hx, hu⟩
    refine ⟨hu, -x, U.neg_mem hu, el_ext ?_⟩
    intro i
    rw [he, Mor.map_neg]; split
    · rename_i h; rw [mem_face.mp hx i (by simpa using h), neg_zero]
    · exact neg_neg _

private theorem rdist_cut [QLinear C] [Measured C] [LengthComplete C]
    (U : Sb (bipro X)) :
    rdist U (e.sub U) =
      2 * (rk U - rk (face X s ⊓ U) - rk (face X sᶜ ⊓ U)) := by
  have disj : (face X s ⊓ U) ⊓ (face X sᶜ ⊓ U) = ⊥ := by
    refine le_bot_iff.mp ((inf_le_inf inf_le_left inf_le_left).trans ?_)
    simp [← face_inter]
  have i := rk_sup_add_rk_inf (face X s ⊓ U) (face X sᶜ ⊓ U)
  rw [← split_cut s e he, disj, rk_bot] at i
  rw [rdist_eq]
  linarith [rk_sup_add_rk_inf U (e.sub U), e.rk_sub U]

end

variable [Measured C] [LengthComplete C] {F : Score (Sb (bipro X))}

theorem Score.charge_bit :
    charge X (fun i => if i ∈ s then 1 else -1) =
      ((ind (face X s)).scale 2).addConst (-1) := by
  apply Score.ext
  funext t
  rw [ge_charge, ge_addConst, ge_scale _ zero_lt_two, ge_ind]
  split
  · rw [← face_univ (X := X)]
    congr 1
    ext i
    simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true]
    split <;> linarith
  split
  · congr 1
    ext i
    simp only [Set.mem_ofPred_eq]
    have lo : -1 < t := by linarith
    have hi : t ≤ 1 := by linarith
    by_cases h : i ∈ s <;> simp [h, hi, lo]
  rw [← face_empty (X := X)]
  congr 1
  ext i
  simp only [Set.mem_ofPred_eq, Set.notMem_empty, iff_false]
  split <;> intro <;> linarith

theorem Score.nd1_eq_width [QLinear C] (hf : F.L1)
    (he : ∀ i x, proj X i (e.hom x) = if i ∈ s then proj X i x else -proj X i x) :
    F.nd1 (e.score F) = F.width (fun i => if i ∈ s then 1 else -1) := by
  classical
  have h : -(fun i => if i ∈ s then (1:ℝ) else -1) =
      fun i => if i ∈ sᶜ then 1 else -1 := by
    funext i; by_cases hi : i ∈ s <;> simp [hi]
  rw [nd1, width, h, charge_bit, charge_bit, npair, npair, ← neg_div, ← sub_div,
    pair_bit hf, pair_bit hf]
  have hr := rk_sup_add_rk_inf (face X s) (face X sᶜ)
  rw [← face_inter, ← face_union] at hr
  simp only [Set.inter_compl_self, Set.union_compl_self, face_univ, face_empty,
    rk_bot, add_zero] at hr
  have key : F.d1 (e.score F) =
      2 * (F.mean - F.pair (ind (face X s)) - F.pair (ind (face X sᶜ))) := by
    have a := pair_ind_by_layer hf (face X s)
    have b := pair_ind_by_layer hf (face X sᶜ)
    have m := mean_by_layer hf
    rw [d1_eq_integral, a.2, b.2, m.2, ← integral_sub m.1 a.1,
      ← integral_sub (m.1.sub' a.1) b.1, ← integral_const_mul]
    refine integral_congr_ae (.of_forall fun t => ?_)
    dsimp only
    rw [IsoA.ge_score, rdist_cut s e he]
    split <;> linarith
  rw [key]
  ring

end OAI.NumberTheory.Langlands
