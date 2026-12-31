module

public import OAI.NumberTheory.Langlands.LatticeModifications.Step.Pitch
public import OAI.NumberTheory.Langlands.LatticeModifications.Tag.ThetaShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Gauge.Beat
public import OAI.NumberTheory.Langlands.LatticeModifications.Step.EdgeRaw

/-!
# Pitch after retagging
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} {P : Profile n E} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {t t' : Tag p K} {s : Step n E} {r d : ℝ}


namespace Tag

omit [CompleteSpace K] in
lemma mer_norm_one (t : Tag p K) : ‖t.mer‖ = 1 := by
  have h : (1 : ℝ) ≤ ‖t.merZ.val‖ * ‖(t.merZ⁻¹).val‖ := by
    rw [← norm_one (α := M),← t.merZ.val_inv]
    exact norm_mul_le ..
  refine t.norm_mer_le.antisymm ?_
  rw [merZ_val,MF.norm_ofWB] at h
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _) t.norm_inv_merZ_le)

lemma norm_theta_stable [IsAlgClosed K] (x : B)
    (h : ‖t.mer-t'.mer‖ * ‖x‖ < ‖t.theta x‖) :
    ‖t'.theta x‖ = ‖t.theta x‖ := by
  obtain ⟨a,ha⟩ := t.exists_theta_teich (t.theta x)
  rw [← ha,norm_theta_teich] at h ⊢
  obtain ⟨y,hy⟩ : t.mer ∣ x - WB.teich p a :=
    (t.theta_eq_zero _).mp (by rw [map_sub,ha,sub_self])
  have hx : ‖a‖ ≤ ‖x‖ := by rw [← t.norm_theta_teich a,ha]; exact t.norm_theta_le _
  have he : ‖y‖ ≤ ‖x‖ := by
    rw [← one_mul ‖y‖,← t.mer_norm_one,← norm_mul,← hy]
    rw [sub_eq_add_neg]
    exact (IsUltrametricDist.norm_add_le_max ..).trans (max_le le_rfl (by rwa [norm_neg,WB.norm_teich]))

  have hd : ‖t'.theta x - t'.theta (WB.teich p a)‖ < ‖a‖ := by
    rw [← map_sub,hy,map_mul,
      show t'.theta t.mer = t'.theta (t.mer-t'.mer) from by
        rw [map_sub,show t'.theta t'.mer = 0 from t'.theta_alpha,sub_zero], norm_mul]
    exact (mul_le_mul (t'.norm_theta_le _) ((t'.norm_theta_le _).trans he)
      (norm_nonneg _) (norm_nonneg _)).trans_lt h
  rw [← t'.norm_theta_teich a] at hd ⊢
  have hm := IsUltrametricDist.norm_eq_of_add_norm_lt_max (x := t'.theta x)
    (y := -(t'.theta (WB.teich p a))) (by rw [norm_neg,← sub_eq_add_neg]; exact hd.trans_le (le_max_right ..))
  simpa using hm

end Tag

namespace Step.Edge

omit [CompleteSpace K] in
private lemma raw_block (a : s.Edge t.mer) (e hi) :
    s.block e hi (Gauge.matrix a.src) = s.block e hi a.raw := by
  rw [← near_raw]
  apply Matrix.ext
  intro i j
  change (if s.High e i.val ∧ ¬ s.High e j.val then _ else _) = _
  split
  · rename_i h
    cases hi
    · exact False.elim (i.2 h.1)
    · exact False.elim (h.2 j.2)
  · rfl

lemma pitch_retag [IsAlgClosed K] (a : s.Edge t.mer) (ha : a.src.Pole r) (hr : 0 ≤ r)
    (ht : ‖t.mer - t'.mer‖ ≤ Real.exp (-d)) (hd : 2*n*r < d)
    (b : s.Edge t'.mer) (eq : b.raw = a.raw) (e hi) :
    b.pitch e hi = a.pitch e hi := by
  rw [pitch,pitch,notes_det,notes_det,raw_block,eq,← raw_block]
  suffices
      ‖t.mer-t'.mer‖ * ‖(s.block e hi (Gauge.matrix a.src)).det‖ <
      ‖t.theta (s.block e hi (Gauge.matrix a.src)).det‖ by
    rw [Tag.norm_theta_stable _ this]
  have hp : ‖(s.block e hi (Gauge.matrix a.src)).det‖ ≤ Real.exp (n*r) := by
    refine (Gauge.norm_det_le (b := r) _ (fun _ _ => ha.1 ..)).trans
      (Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right ?_ hr))
    exact Nat.cast_le.mpr ((Fintype.card_subtype_le _).trans (Fintype.card_fin _).le)
  apply (mul_le_mul ht hp (norm_nonneg _) (Real.exp_pos _).le).trans_lt
  rw [← Real.exp_add, ← notes_det, ← Real.lt_log_iff_exp_lt
    (norm_pos_iff.mpr (notes_det_ne a e hi))]
  have h := (abs_le.mp ((thin_of_pole ha).pitch_le hr e hi)).2
  rw [pitch] at h
  linarith

end Step.Edge
end OAI.NumberTheory.Langlands.LatticeModifications
