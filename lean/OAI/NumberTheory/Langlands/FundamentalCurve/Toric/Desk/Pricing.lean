module

public import OAI.NumberTheory.Langlands.BaseAmbient
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Prices
public import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Desk.DeskTwist
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.UniformFlag
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.StripBudget
import OAI.NumberTheory.Langlands.FundamentalCurve.Toric.Aligned

/-!
# Perturbation pricing identity packets
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.FundamentalCurve.Toric

open ArithmeticIntersections Arith _root_.OAI.NumberTheory.Langlands.FundamentalCurve.Comp Amp

namespace Desk

variable (D : Desk)

abbrev plaza := D.B.prime D.p

def J (w t : ℝ) : (D.T w).Cut := (D.H w).pkt idSite t

def Pricing (w : ℝ) (x : D.plaza.Lat (D.T w)) :=
  D.plaza.canSpec.Uniform (D.J w) w D.R eta x

def floorPrice (w : ℝ) : D.plaza.Lat (D.T w) :=
  open Classical in if h : ∃ x, D.Pricing w x then h.choose else 0

abbrev stall (w : ℝ) := (D.floorPrice w).form.rep


variable [AxesAPI] {w t : ℝ}

theorem J_mono (hw : 0 ≤ w) : Monotone (D.J w) :=
  (AxesAPI.law D.r hw).mono _

theorem J_rank (hw : 0 ≤ w) (t : ℝ) :
    Ranked.rk (D.J w t) = min w (max t 0) :=
  (AxesAPI.law D.r hw).packet_rank _ _

theorem J_top (hw : 0 ≤ w) (ht : w ≤ t) : D.J w t = ⊤ := by
  apply eq_of_le_of_rk_ge le_top
  rw [Sb.rk_top, D.J_rank hw, max_eq_left (hw.trans ht), min_eq_left ht]
  exact le_of_eq (AxesAPI.law D.r hw).rank

theorem J_zero (hw : 0 ≤ w) : D.J w 0 = ⊥ := by
  refine (eq_of_le_of_rk_ge bot_le ?_).symm
  rw [Sb.rk_bot, D.J_rank hw, max_self, min_eq_right hw]

variable [HaveCanSpec]

theorem pricing (hw : 0 ≤ w) : D.plaza.canSpec.Uniform (D.J w) w D.R eta (D.floorPrice w) := by
  have h : ∃ x, D.Pricing w x := D.plaza.canSpec.exists_uniform hw D.pos.le eta_pos
    (D.J_mono hw) (D.J_top hw le_rfl) (fun t ht => (D.J_rank hw t).trans (by
      rw [max_eq_left ht.1, min_eq_right ht.2]))
  rw [floorPrice, dite_eq_left h]
  exact h.choose_spec


private theorem stair {a b t : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    {Z : ((D.T a).tensor (D.T b)).Cut}
    (test : ∀ u v, 0 ≤ u → 0 ≤ v → t ≤ v+u →
      Z ≤ (D.J a u).tensor ⊤ ⊔ Sb.tensor ⊤ (D.J b v)) :
    D.plaza.canSpec.Wins ((D.floorPrice a).tensor (D.floorPrice b))
      (-(D.R * (t+3*eta))) Z := by
  let u (i : ℕ) := i * eta
  let v (i : ℕ) := max (t-u i) 0
  have hu : Monotone u := fun _ _ h => mul_le_mul_of_nonneg_right (by exact_mod_cast h) eta_pos.le
  have hu0 i : 0 ≤ u i := mul_nonneg (Nat.cast_nonneg i) eta_pos.le
  have hv0 i : 0 ≤ v i := le_max_right _ _
  obtain ⟨m,hm⟩ := exists_nat_gt (a / eta)
  apply Specialization.wins_staircase
    (X := fun i => D.J a (u i)) (Y := fun i => D.J b (v i))
    ((D.J_mono ha).comp hu)
    (fun _ _ h => D.J_mono hb (max_le_max (sub_le_sub_left (hu h) _) le_rfl))
    (by simpa [u] using D.J_zero ha)
    (D.J_top ha ((div_lt_iff₀ eta_pos).mp hm).le)
    (fun i _ => test _ _ (hu0 i) (hv0 i) (sub_le_iff_le_add.mp (le_max_left _ _)))
  intro i _
  rcases le_or_gt (t-u i) 0 with h|h
  · rw [show v i = 0 by exact max_eq_right h, D.J_zero hb, Sb.tensor_bot]
    exact Specialization.wins_bot
  · rw [show -(D.R * (t+3*eta)) =
        -(D.R * (u (i+1)+eta)) + -(D.R * (v i+eta)) by
      rw [show v i = _ from max_eq_left h.le]
      simp only [u, Nat.cast_add, Nat.cast_one]
      ring]
    exact ((D.pricing ha).wins _ (hu0 _)).tensor ((D.pricing hb).wins _ (hv0 _))


private theorem stepBudget [RawAPI] {a b e : ℝ} (he : 0 ≤ e) (ha : e ≤ a) (hb : e ≤ b)
    {T : D.B.R.Twist}
    (f : ((D.T a).tensor (D.T b)).Budget ((D.T (a-e)).tensor (D.T (b-e)))
      (D.diagonal a b e) T) :
    ((D.floorPrice a).tensor (D.floorPrice b)).form.rep.Budget
      ((D.floorPrice (a-e)).tensor (D.floorPrice (b-e))).form.rep
        (D.diagonal a b e) (T + D.plaza.twist (-(D.R * (e-3*eta)))) := by
  apply ((D.pricing (he.trans ha)).offered.tensor
    (D.pricing (he.trans hb)).offered).budget (b := 0) f
  rintro _ _ ⟨_, _, _, _, ⟨i, ⟨hi,_⟩, rfl, rfl⟩, ⟨j, ⟨hj,_⟩, rfl, rfl⟩, rfl, rfl⟩
  refine ⟨by nlinarith [D.pos], ?_⟩
  rw [show -(D.R*i)+-(D.R*j)+D.R*(e-3*eta) = -(D.R*(i+j-e+3*eta)) by ring]
  apply D.stair (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)
  exact fun _ _ hu hv h => D.diagonal_strip a b he hi hj hu hv (sub_le_iff_le_add.mp h)


theorem step_budget [RawAPI] {a b e : ℝ} (he : 0 ≤ e) (ha : e ≤ a) (hb : e ≤ b)
    {T : D.B.R.Twist}
    (f : ((D.T a).tensor (D.T b)).Budget ((D.T (a-e)).tensor (D.T (b-e)))
      (D.diagonal a b e) T) :
    ((D.stall a).tensor (D.stall b)).Budget
      ((D.stall (a-e)).tensor (D.stall (b-e)))
        (D.diagonal a b e) (T + D.plaza.twist (-(D.R * (e-3*eta)))) := by
  simpa only [Bundle.budget_form_iff, ← Bundle.tensor_form, stall, Form.form_rep]
    using! D.stepBudget he ha hb f

end Desk
end OAI.NumberTheory.Langlands.FundamentalCurve.Toric
