module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wheel.Wheel
public import OAI.NumberTheory.Langlands.LatticeModifications.PointJob.Potter
public import OAI.CategoryTheory.Langlands.GenRedGap
import OAI.Combinatorics.Langlands.GapSup

/-!
# Leakage of a wheel

Normalize output ranks by the inverse spectator width. Leakage
is input rank minus normalized image rank.
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Wheel

open CategoryTheory.Langlands Combinatorics.Langlands

open PointJob
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]
  [LocalCore C] [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
  {A W B R V : FB C} {d e c : ℝ}

structure Pays (B : FB C) (c : ℝ) : Prop where
  pos : 0 < c
  fee : c * width B = 1

variable (f : Mor (W ⊗ₒ B) V) (p : Pays B c)

def cost (c : ℝ) (d : ℝ) (X : Sb (win d W)) : ℝ :=
  rk X - c * rk (turn f d X)

include p in
lemma loss (X Y : Sb (win d W)) :
    c * gap (turn f d X) (turn f d Y) ≤ gap X Y :=
  (mul_le_mul_of_nonneg_left (turn_gap ..) p.pos.le).trans_eq
    (by rw [← mul_assoc,p.fee,one_mul])

include p in
lemma diff (X Y : Sb (win d W)) :
    cost f c d X - cost f c d Y ≤ gap X Y := by
  have h := (mul_le_mul_of_nonneg_left (sub_rk_le_gap ..) p.pos.le).trans (loss f p Y X)
  rw [gap,inf_comm] at h
  rw [gap,cost,cost]
  linarith only [h]

lemma cost_up (h : d ≤ e) (X : Sb (win d W)) :
    cost f c e ((up W h).push X) = cost f c d X := by
  rw [cost,cost,turn_up]
  simp only [Sb.rk_eq,(len C).sb_push_monic (monic_up _ h)]

variable [GenericKit.{0}] [LengthComplete C]

def leak (p : Pays B c) : Leak W where
  cost := cost f c
  diff := diff f p
  clip h X := by
    rw [← cost_up f h]
    apply sub_nonpos.mp
    exact (diff f p ..).trans_eq (gap_eq_zero.mpr (Mor.push_le_iff.mpr le_rfl))
  delay {d e} hd h K := by
    have he := hd.trans_le h
    have le := (div_le_div_iff₀ hd he).mp
      (mono_gap_push_genRed f (K.tensor (⊤ : Sb (gen C B))) ⊥ h)
    rw [genRed_strip,genRed_strip,genRed_bot,genRed_bot] at le
    simp only [gap,inf_bot_eq,Sb.rk_bot,sub_zero, ← turn_apply] at le
    rw [cost,cost,rk_genRed,rk_genRed,max_eq_left hd.le,max_eq_left he.le]
    linarith only [mul_le_mul_of_nonneg_left le p.pos.le]

variable (j : IsoA (A ⊗ₒ R) V)

def silvering : Mirror A V where
  ray := ray j.hom
  see := mirror j

lemma shines (hw : width R = 1) : (silvering j).Shines where
  weight _ := hw
  red _ K := (genRed_ray j K).symm
  tau _ := mirror_tau _

def piece (p : Pays B c) : Potter A W V where
  mirror := silvering j
  cast := ray f
  turn := turn f
  leak := leak f p

include p in
lemma small (K : Sb (gen C W)) : c * rk (ray f K) ≤ rk K :=
  (mul_le_mul_of_nonneg_left (ray_small ..) p.pos.le).trans_eq
    (by rw [← mul_assoc,p.fee,one_mul])

end OAI.NumberTheory.Langlands.LatticeModifications.Wheel
