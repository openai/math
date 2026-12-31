module

public import OAI.NumberTheory.Langlands.LatticeModifications.Epic.Stamp
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.DepthCuts

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Epic

open Mirror Depths
open scoped Ac

variable {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C]

omit [TauDepth C] in
lemma cost_quot {X : C} (s : Sb X) :
    gap ⊤ s = len _ s.quot := by
  rw [gap, top_inf_eq, Sb.rk_top, Sb.rk_eq]
  linarith [(len _).sb_add_quot s]

lemma cost_depth {X : C} (s : Sb X) (t : ℝ) :
    gap ⊤ (s ⊔ D t X) = (len _).h s.quot t := by
  change _ = len _ (D t s.quot).quot
  rw [← cost_quot (D t s.quot)]
  have gc := s.proj.gap_gc ⊤ (D t s.quot)
  rwa [Mor.push_top, s.proj_epic.range, ← push_D t s.proj_epic,
    Mor.pull_push, s.ker_proj, sup_comm, push_D t s.proj_epic, eq_comm] at gc

namespace Stamp

open CategoryTheory.Langlands

variable {g : Gear} {B : g.N} {X : FB C}
variable (σ : Stamp g B X)

lemma sp_bot : σ.sp ⊥ = ⊤ := by
  simpa using σ.sp_ker 0

lemma antitone : Antitone σ.sp := by
  intro s t h
  rw [← gap_eq_zero, σ.gap_sp, gap_eq_zero.mpr h, mul_zero]

lemma colength_sp (s) : gap ⊤ (σ.sp s) = σ.factor * rk s := by
  rw [← σ.sp_bot, σ.gap_sp, gap, inf_bot_eq, Sb.rk_bot, sub_zero]

lemma sp_inf (s t) : σ.sp (s ⊓ t) = σ.sp s ⊔ σ.sp t := by
  symm
  refine eq_of_le_of_rk_ge (sup_le (σ.antitone inf_le_left) (σ.antitone inf_le_right)) ?_
  have h := σ.gap_sp s t
  rw [gap_eq, gap] at h
  have h₁ := σ.colength_sp (s ⊓ t)
  have h₂ := σ.colength_sp t
  rw [gap, top_inf_eq] at h₁ h₂
  rw [inf_comm t] at h
  linarith

lemma sp_sup (s t) : σ.sp (s ⊔ t) = σ.sp s ⊓ σ.sp t := by
  refine eq_of_le_of_rk_ge (le_inf (σ.antitone le_sup_left) (σ.antitone le_sup_right)) ?_
  have h := σ.gap_sp s t
  rw [gap, gap_eq] at h
  have h₁ := σ.colength_sp (s ⊔ t)
  have h₂ := σ.colength_sp s
  rw [gap, top_inf_eq] at h₁ h₂
  rw [sup_comm t] at h
  linarith

variable [LengthComplete C] [GenericSeed.{0}]

lemma sp_tail (s : Sb (gen C X)) (t : ℝ) :
    σ.sp (genTail g.c.W t s) = σ.red s ⊔ D t _ := by
  rcases le_total t g.c.W with h | h
  · rw [genTail_of_le h, ← genRed_up s h, Mor.push_pull, σ.sp_inf,
      (ExactA.iff_range.mp (exact_up_tau X h)), tau_ker, σ.sp_ker]; rfl
  · rw [genTail_of_ge h, (g.g.killed B).mono h, sup_bot_eq]; rfl

lemma cost_seed (s : Sb (gen C X)) (t : ℝ) :
    gap ⊤ (σ.red s ⊔ D t _) = max (min t g.c.W) 0 * (σ.factor * rk s) := by
  rw [← sp_tail, colength_sp, rk_genTail]; ring

lemma flat (s : Sb (gen C X)) : (len _).Flat g.c.W (σ.red s).quot := by
  refine ⟨(g.g.killed _).quot _, σ.factor * rk s, ?_⟩
  intro t
  rw [← cost_depth, cost_seed]

lemma len_quot (s : Sb (gen C X)) :
    len _ (σ.red s).quot = g.c.W * (σ.factor * rk s) := by
  rw [← cost_quot, red, colength_sp, rk_genRed, max_eq_left g.c.pos.le]; ring

lemma pressure (s r : Sb (gen C X)) (t : ℝ) :
    gap (σ.red s) (σ.red r ⊔ D t _) ≤
      max (min t g.c.W) 0 * (σ.factor * gap r s) := by
  rw [← sp_tail, red, gap_sp, gap, gap]
  have h : genTail g.c.W t (r ⊓ s) ≤
      genTail g.c.W t r ⊓ genRed g.c.W s := by
    refine le_inf (genTail_mono _ _ inf_le_left) ?_
    apply le_trans (genTail_mono _ _ inf_le_right)
    rcases le_total t g.c.W with ht | ht
    · rw [genTail_of_le ht, ← genRed_up s ht, Mor.push_pull]
      exact inf_le_left
    · rw [genTail_of_ge ht]
  rw [mul_left_comm (max _ _) σ.factor]
  apply mul_le_mul_of_nonneg_left _ σ.pos.le
  apply le_trans (sub_le_sub_left (rk_mono h) _)
  rw [rk_genTail, rk_genTail, mul_sub]
end Stamp

end OAI.NumberTheory.Langlands.LatticeModifications.Epic
