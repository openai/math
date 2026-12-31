module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Exhibit
public import OAI.NumberTheory.Langlands.FB.FBTensor

import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayTensor
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Tensor and visibility

Visible projected prices add; equivalently we can test the gain
by any new column compared with a cylinder of old columns.
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths

variable {C : Ac} [Abel C] [TauDepth C]
variable {H : ℝ} {A : FB C}

theorem spend_win (A : FB C) (H : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    spend u ⊤ = (tau (H-u) (win H A)).ker := by
  have h : H-u ≤ H := sub_le_self H hu
  rw [← ExactA.iff_range.mp (exact_up_tau A h)]
  have e := down_up A h
  rw [sub_sub_cancel] at e
  rw [spend, ← e, Mor.seq_push, Mor.push_top, (epic_down A h).range, Mor.push_top]

variable [Measured C]

theorem through_spend (s : Sb (win H A)) {u : ℝ} (hu : 0 ≤ u) :
    through s (H-u) = rk (s ⊓ spend u ⊤) := by
  rw [through_ker, spend_win _ _ hu]

variable [LocalCore C] {X : C} {u : ℝ}

private theorem tail (hx : Killed H X) (hu : 0 ≤ u) (hp : u ≤ H) :
    ∫ t in u..H, (len C).profile X t = rk (spend u (⊤ : Sb X)) := by
  rw [spend, Mor.push_top, tau_range, Sb.rk_eq, Length.sb_D,
    Length.integral_profile _ _ hu (hu.trans hp), Length.h_killed _ hx]

private theorem integral_sub_profile (s : Sb (win H A)) (hu : 0 ≤ u) (hp : u ≤ H) :
    ∫ t in u..H, ((len C).profile (win H A) t - (len C).profile s.quot t)
     = through s (H-u) := by
  rw [intervalIntegral.integral_sub (Length.intervalIntegrable_profile ..)
    (Length.intervalIntegrable_profile ..),
    tail (killed_win _ _) hu hp,
    tail ((killed_win _ _).epic s.proj_epic) hu hp,
    through_spend s hu]
  have h := (len C).sb_push_add s.proj (spend u ⊤)
  rw [push_spend, Mor.push_top, s.proj_epic.range, s.ker_proj, inf_comm] at h
  exact sub_eq_of_eq_add' h.symm

variable [SemTensor C] [TailTensor C] [Subsingleton (Eval C)]
variable {s : Sb (win H A)} {m ε : ℝ}

open intervalIntegral

private theorem tail_gap (h : Exhibit H s m u ε) (hx : Killed H X) (hp : u ≤ H) :
    m * rk (spend u (⊤ : Sb X)) ≤
    len C (win H A ⊗ₒ X) - len C (s.quot ⊗ₒ X) + ε * (len C).profile X 0 := by
  let f (t) := m * (len C).profile X t
  let g (t) := (len C).profile (win H A ⊗ₒ X) t - (len C).profile (s.quot ⊗ₒ X) t
  let p (t) := (len C).profile (win H A) t - (len C).profile s.quot t
  have I Y := (len C).intervalIntegrable_profile Y u H
  have ig : IntervalIntegrable g MeasureTheory.volume u H := (I _).sub (I _)
  have ip : IntervalIntegrable p MeasureTheory.volume u H := (I _).sub (I _)
  have nn := h.price.trans hp
  calc
    _ = ∫ t in u..H, f t := by rw [← tail hx h.price hp, ← integral_const_mul]
    _ ≤ ∫ t in u..H, (g t + (m - p t)*(len C).profile X 0) := by
      apply integral_mono hp ((I _).const_mul _)
        (ig.add ((intervalIntegrable_const.sub ip).mul_const _))
      intro t
      have le : 0 ≤ m - p t :=
        sub_nonneg.mpr ((profile_quot_drop s t).trans h.cap)
      have e : g t = p t * (len C).profile X t := by
        unfold g p
        rw [profile_tensor_scalar, profile_tensor_scalar, sub_mul]
      change f t ≤ g t + _
      rw [e]
      unfold f
      linarith only [mul_le_mul_of_nonneg_left ((len C).profile_le_initial X t) le]
    _ ≤ _ := by
      rw [integral_add ig ((intervalIntegrable_const.sub ip).mul_const _)]
      apply add_le_add
      · have epi := s.proj_epic.tensor (show (aid X).Epic from fun x ↦ ⟨x,Mor.aid_apply _⟩)
        unfold g
        rw [integral_sub (I _) (I _), Length.integral_profile _ _ h.price nn,
          Length.integral_profile _ _ h.price nn, Length.h_killed _ (hx.tensor_left _),
          Length.h_killed _ (hx.tensor_left _)]
        linarith only [(len C).h_epic epi u]
      · rw [integral_mul_const, integral_sub intervalIntegrable_const ip,
          integral_const, smul_eq_mul, mul_comm _ m]
        refine mul_le_mul_of_nonneg_right ?_ (Length.profile_nonneg ..)
        unfold p
        rw [integral_sub_profile _ h.price hp]
        exact sub_le_iff_le_add'.mpr (h.test le_rfl)

private theorem rank_tensor (h : Exhibit H s m u ε) (hx : Killed H X) (r : Sb X) :
    m * rk (spend u r) ≤ rk (s.tensor r) + ε * thick r := by
  rcases le_total u H with hp | hp
  · rw [rk_tensor _ _ hx]
    have a := tail_gap h (hx.monic r.incl_monic) hp
    rw [Sb.rk_eq, ← (len C).sb_push_monic r.incl_monic, push_spend, Mor.push_top,
      r.range_incl] at a
    exact a
  · rw [spend_killed (hx.mono hp),Sb.rk_bot,mul_zero]
    exact add_nonneg ((len C).sb_nonneg _) (mul_nonneg h.err (thick_nonneg _))

theorem Exhibit.display (h : Exhibit H s m u ε) (hx : Killed H X) (r v : Sb X) :
    m * gap (spend u r) v ≤
      gap (s.tensor r) ((⊤ : Sb (win H A)).tensor v) + ε * thick r := by
  have a := rank_tensor h (hx.epic v.proj_epic) (v.proj.push r)
  have e := v.proj.gap_gc (spend u r) ⊥
  rw [gap_eq,sup_bot_eq,Sb.rk_bot,sub_zero,push_spend,Mor.pull_bot,v.ker_proj] at e
  rw [← e, gap_tensor_vs_full]
  exact a.trans (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (thick_push_le ..) h.err))

variable {B : FB C} {v : ℝ}

omit [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
theorem Exhibit.clip (h : Exhibit H s m u ε) :
    Exhibit H (s ⊓ spend u ⊤) m u ε := by
  refine ⟨h.price,(thick_mono inf_le_left).trans h.cap,?_⟩
  rw [through_spend _ h.price, inf_right_idem, ← through_spend _ h.price]
  exact h.full

omit [SemTensor C] [TailTensor C] [Subsingleton (Eval C)] in
private theorem rank_clip (h : Exhibit H s m u ε) (hv : 0 ≤ v) :
    (H-(v+u))*m ≤ rk (spend v (s ⊓ spend u ⊤)) + ε := by
  have a := through_cap h.clip.cap v
  have b := h.test le_rfl
  rw [through_spend _ h.price] at b
  rw [max_eq_left hv, through, gap, inf_eq_right.mpr (spend_le ..)] at a
  linarith only [a,b]

omit [Subsingleton (Eval C)] in
theorem tensor_spent (hu : 0 ≤ u) (hv : 0 ≤ v)
    (s : Sb (win H A)) (r : Sb (win H B)) :
    (s ⊓ spend u ⊤).tensor (r ⊓ spend v ⊤) ≤ s.tensor r ⊓ spend (u+v) ⊤ := by
  refine le_inf (Sb.tensor_mono inf_le_left inf_le_left)
    ((Sb.tensor_mono inf_le_right inf_le_right).trans ?_)
  rw [tensor_spend_left,tensor_spend_right, ← spend_add hu hv]
  exact spend_mono _ le_top

theorem Exhibit.tensor (h : Exhibit H s m u ε)
    {r : Sb (win H B)} {m' ε' : ℝ}
    (hr : Exhibit H r m' v ε') :
    Exhibit H (s.tensor r) (m*m') (u+v) (ε*m' + m*ε') := by
  refine exhibit_of_pos (add_nonneg h.price hr.price)
    ((thick_tensor ..).trans (mul_le_mul h.cap hr.cap (thick_nonneg _) h.mass))
    (add_nonneg (mul_nonneg h.err hr.mass) (mul_nonneg h.mass hr.err)) fun _ ↦ ?_
  have a := (rank_tensor h.clip (killed_win _ _) (r ⊓ spend v ⊤)).trans
    (add_le_add (rk_mono (tensor_spent h.price hr.price _ _))
      (mul_le_mul_of_nonneg_left hr.clip.cap h.err))
  have b := mul_le_mul_of_nonneg_left (rank_clip hr h.price) h.mass
  have c := through_spend (A := A ⊗ₒ B) (s.tensor r) (add_nonneg h.price hr.price)
  rw [c]
  linarith only [a,b]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
