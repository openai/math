module

public import OAI.NumberTheory.Langlands.LatticeModifications.Tag.ThetaShift
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Complete
public import OAI.NumberTheory.Langlands.LatticeModifications.Exchange.Nonassoc

/-!
# Constants for crossing a second tag
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Exchange

open _root_.OAI.NumberTheory.Langlands.Witt

variable {n p : ℕ} {E : Type} [Fact p.Prime]
  {K : Type} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [CharP K p] [PerfectRing K p]

local notation "A" => WittVector p (unitBall K)
local notation "R" => Witt.Frame p K
local notation "B" => WB p K
local notation "M" => MF p K

variable {x y : Step n E} {γ α : Tag p K}
  {X Y Z Y' : Coset n E (WittVector p (unitBall K)) (Witt.Frame p K)}

open Gauge (matrix)

/-- A unit representing the first tag modulo the second,
with prescribed roots to rebalance determinants. -/
structure MerPin (x : Step n E) (γ α : Tag p K) (L : ℝ) where
  value : Bˣ
  scale : E → Bˣ
  dvd : α.mer ∣ γ.mer - value.val
  pow (e) : scale e ^ n = value ^ Fintype.card (x.BlockIdx e true)
  le : ‖value.val‖ ≤ 1
  le' : Real.exp (-L) ≤ ‖value.val‖

namespace MerPin

lemma of_separates [IsAlgClosed K] {t : unitBall K} {L : ℝ} (x : Step n E)
    (hs : Separates γ α t) (hL : -Real.log ‖t‖ ≤ L) :
    Nonempty (MerPin x γ α L) := by
  obtain ⟨ht,hb⟩ := separates_eval_iff.mp hs.symm
  have ht' := norm_pos_iff.mpr ht
  obtain ⟨z,hz⟩ := α.exists_theta_teich (α.theta γ.mer)
  have hnorm : ‖Untilt.eval α.primitive γ.α‖ = ‖z‖ := by
    rw [← α.norm_theta_teich z,hz, Tag.mer,Tag.theta_of]; rfl
  rw [hnorm] at hb
  have hz' := norm_pos_iff.mp (ht'.trans_le hb)
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq z (x.rank_pos.trans_le x.rank_le)
  have ha' : a ≠ 0 := by
    intro e; rw [e,zero_pow (x.rank_pos.trans_le x.rank_le).ne'] at ha
    exact hz' ha.symm

  let u : Bˣ := ((isUnit_iff_ne_zero.mpr ha').map (WB.teich p)).unit
  have hu : (u ^ n).val = WB.teich p z := by rw [← ha,map_pow]; rfl
  refine ⟨⟨u ^ n, fun e => u ^ Fintype.card (x.BlockIdx e true), ?_, ?_, ?_, ?_⟩⟩
  · exact (α.theta_eq_zero _).mp (by rw [hu,map_sub,hz,sub_self])
  · intro e
    rw [← pow_mul,← pow_mul,mul_comm]
  · rw [hu, WB.norm_teich, ← hnorm]
    exact (Untilt.eval _ _).2
  · rw [hu, WB.norm_teich]
    exact le_trans ((Real.le_log_iff_exp_le ht').mp (by linarith)) hb

variable {L : ℝ} (π : MerPin x γ α L)

lemma theta_value : α.theta π.value.val = α.theta γ.mer :=
  (sub_eq_zero.mp (by rw [← map_sub]; exact (α.theta_eq_zero _).mpr π.dvd)).symm

lemma theta_scale_ne (e : E) : α.theta (π.scale e).val ≠ 0 :=
  ((π.scale e).isUnit.map _).ne_zero

lemma theta_scale_log (e : E) :
    Real.log ‖α.theta (π.scale e).val‖ =
      Real.log ‖Untilt.eval α.primitive γ.α‖ *
        Fintype.card (x.BlockIdx e true) / n := by
  have h := congrArg (fun v => Real.log ‖α.theta v.val‖) (π.pow e)
  simp only [Units.val_pow_eq_pow_val,map_pow,norm_pow,Real.log_pow,theta_value] at h
  rw [Tag.mer,Tag.theta_of] at h
  have hn : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr (x.rank_pos.trans_le x.rank_le)).ne'
  rw [eq_div_iff hn,mul_comm,h,mul_comm]
  rfl

omit [CompleteSpace K] in
lemma scale_bounds (e : E) :
    Real.exp (-L) ≤ ‖(π.scale e).val‖ ∧ ‖(π.scale e).val‖ ≤ 1 := by
  have hn := x.rank_pos.trans_le x.rank_le
  have h := congrArg (fun v => ‖v.val‖) (π.pow e)
  simp only [Units.val_pow_eq_pow_val,norm_pow] at h
  constructor
  · apply le_of_pow_le_pow_left₀ hn.ne' (norm_nonneg _)
    rw [h]
    exact le_trans (pow_le_pow_left₀ (Real.exp_pos _).le π.le' n)
      (pow_le_pow_of_le_one (norm_nonneg _) π.le
        ((Fintype.card_subtype_le _).trans (Fintype.card_fin _).le))
  · apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
    rw [h,one_pow]
    exact pow_le_one₀ (norm_nonneg _) π.le

end MerPin
end OAI.NumberTheory.Langlands.LatticeModifications.Exchange
