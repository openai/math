module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.PayBasic
import OAI.CategoryTheory.Langlands.TailTensorExact
import OAI.NumberTheory.Langlands.CoreBasic
import OAI.NumberTheory.Langlands.Length.Integral
import OAI.NumberTheory.Langlands.TensorSbBasic

/-!
# Gap calculus in a scalar tail tensor category

In particular independent crossing losses and even overlap with an
arbitrary other cylinder are charged with that cylinder's thickness.
Requires no MDS or star tensor product.
-/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands

open scoped Ac
open Depths MeasureTheory

variable {C : Ac} [Abel C] [TauDepth C] [Measured C] [LocalCore C] {X Y : C} {H : ℝ}

theorem thick_push_monic {f : Mor X Y} (hf : f.Monic) (s : Sb X) :
    thick (f.push s) = thick s := by
  apply le_antisymm (thick_push_le ..)
  have e : f.push s = (s.incl ≫ₐ f).range := by rw [Mor.range_seq, s.range_incl]
  rw [e]
  have h : (s.incl ≫ₐ f).factor.Monic := by
    apply Mor.Monic.of_seq (g := (s.incl ≫ₐ f).range.incl)
    rw [Mor.factor_incl]
    exact s.incl_monic.seq hf
  exact (len C).profile_monic h 0

theorem profile_quot_drop (s : Sb X) (t : ℝ) :
    (len C).profile X t - (len C).profile s.quot t ≤ thick s := by
  rw [← Length.profile_clamp, ← Length.profile_clamp _ s.quot]
  let t' := max t 0
  let f := Dmap t' s.proj
  have e : (D t' X).incl.push f.ker ≤ s := by
    apply le_trans _ s.ker_proj.le
    rw [Mor.push_le_iff]
    rw [← Mor.ker_seq, ← Dmap_incl]
    exact Mor.ker_le_seq ..
  have ek := thick_mono e
  rw [thick_push_monic (D t' X).incl_monic] at ek
  have h := (len C).profile_zero_exact f.exact_ker
  rw [Length.profile_D _ _ (le_max_right ..) le_rfl, add_zero,
    Length.profile_D _ _ (le_max_right ..) le_rfl, add_zero] at h
  exact (sub_le_iff_le_add.mpr h).trans ek

private theorem integrable_prof (X : C) :
    IntegrableOn ((len C).profile X) (Set.Ioi 0) := by
  obtain ⟨_, e⟩ := LocalCore.torsion X
  exact (len C).integrableOn_profile (killed_iff_tau.mpr e)

private theorem vol_prof (X : C) :
    ∫ t in Set.Ioi (0:ℝ), (len C).profile X t = len C X := by
  obtain ⟨_, e⟩ := LocalCore.torsion X
  exact (len C).integral_profile_total (killed_iff_tau.mpr e)

variable [SemTensor C] [TailTensor C]
theorem rk_tensor_full (s : Sb X) (Y : C) :
    rk (s.tensor (⊤ : Sb Y)) = len C (X ⊗ₒ Y) - len C (s.quot ⊗ₒ Y) := by
  rw [Sb.tensor_top, eq_sub_iff_add_eq]
  obtain ⟨he, hp⟩ := tRight_rightExact Y s.short.exact s.proj_epic
  have hr := (len C).rk_add he
  rw [(len C).rk_epic hp] at hr
  exact hr

/-- Rank of a rectangle when the first ambient is a bundle. -/
theorem rk_tensor {A : FB C} (s : Sb (win H A)) (r : Sb Y) (hy : Killed H Y) :
    rk (s.tensor r) = len C (win H A ⊗ₒ r.obj) - len C (s.quot ⊗ₒ r.obj) := by
  rw [Sb.tensor_eq_push_right, Sb.rk_eq,
    (len C).sb_push_monic (monic_win_tensor A hy r.incl_monic),
    ← Sb.rk_eq, ← Sb.tensor_top, rk_tensor_full]

theorem gap_tensor_vs_full (s : Sb X) (r v : Sb Y) :
    gap (s.tensor r) ((⊤ : Sb X).tensor v) = rk (s.tensor (v.proj.push r)) := by
  obtain ⟨he, _⟩ := tLeft_rightExact X v.short.exact v.proj_epic
  have ek : (⊤ : Sb X).tensor v = (X ◁ₐ v.proj).ker := by
    rw [Sb.top_tensor]
    exact ExactA.iff_range.mp he
  rw [ek, ← Mor.pull_bot, ← Mor.gap_gc, Sb.push_tensor, Mor.aid_push,
    gap_eq, sup_bot_eq, Sb.rk_bot, sub_zero]

variable [Subsingleton (Eval C)]

private theorem limProfDiff (X Z Y : C) (b : ℝ)
    (h : ∀ t, ((len C).profile X t - (len C).profile Z t) *
      ((len C).profile Y t - b) ≤ 0) :
    len C (X ⊗ₒ Y) - len C (Z ⊗ₒ Y) ≤ (len C X - len C Z) * b := by
  rw [← vol_prof, ← vol_prof (Z ⊗ₒ Y), ← vol_prof X, ← vol_prof Z,
    ← integral_sub (integrable_prof _) (integrable_prof _),
    ← integral_sub (integrable_prof _) (integrable_prof _), ← integral_mul_const]
  apply integral_mono ((integrable_prof _).sub (integrable_prof _))
    (((integrable_prof _).sub (integrable_prof _)).mul_const b)
  intro t
  simp only [Pi.sub_apply, profile_tensor_scalar]
  linarith only [h t]

/-- Changing the first side. -/
theorem gap_tensor {A : FB C} (s v : Sb (win H A)) (r : Sb Y) (hy : Killed H Y) :
    gap (s.tensor r) (v.tensor r) ≤ gap s v * thick r := by
  have eg : gap s v = len C v.quot - len C (s ⊔ v).quot := by
    rw [gap_eq, Sb.rk_eq, Sb.rk_eq]
    linarith only [(len C).sb_add_quot v, (len C).sb_add_quot (s ⊔ v)]
  rw [eg, gap_eq, ← Sb.sup_tensor, rk_tensor _ _ hy, rk_tensor _ _ hy, sub_sub_sub_cancel_left]
  refine limProfDiff _ _ _ _ fun t => mul_nonpos_of_nonneg_of_nonpos
    (sub_nonneg.mpr ((len C).profile_epic (Sb.quotOfLE_epic le_sup_right) t))
    (sub_nonpos.mpr ((len C).profile_le_initial _ _))

theorem len_tensor_bound (X Y : C) :
    len C (X ⊗ₒ Y) ≤ (len C).profile X 0 * len C Y := by
  rw [← vol_prof, ← vol_prof Y, ← integral_const_mul]
  apply integral_mono (integrable_prof _) ((integrable_prof _).const_mul _)
  intro t
  change (len C).profile _ t ≤ _
  rw [profile_tensor_scalar]
  exact mul_le_mul_of_nonneg_right ((len C).profile_le_initial _ _) ((len C).profile_nonneg _ _)

/-- Delivered thickness in a bundle window. -/
theorem mul_gap_le_gap_tensor {A : FB C} {s : Sb (win H A)} {m : ℝ}
    (hs : m ≤ len C (win 1 A) - (len C).profile s.quot 0)
    (r v : Sb Y) (hy : Killed H Y) :
    m * gap r v ≤ gap (s.tensor r) ((⊤ : Sb (win H A)).tensor v) := by
  let Z := (v.proj.push r).obj
  have erz : gap r v = len C Z := by
    rw [Sb.gap_eq_rk, Length.rk_incl_seq]
    rfl
  have hz := hy.epic v.proj_epic
  rw [erz, gap_tensor_vs_full, rk_tensor _ _ hz]
  obtain ⟨e, he⟩ := scalar_eval (C := C)
  have el := evlen_win_tensor e A (hz.monic (v.proj.push r).incl_monic)
  rw [he] at el
  rw [el]
  exact (mul_le_mul_of_nonneg_right hs ((len C).nonneg Z)).trans (by
    rw [sub_mul]
    exact sub_le_sub le_rfl (len_tensor_bound ..))

/-- Even the overlap of cylinders has a thickness bound. -/
theorem tensor_overlap_bound (s : Sb X) (r : Sb Y) :
    rk (s.tensor ⊤ ⊓ (⊤ : Sb X).tensor r) ≤ rk s * thick r := by
  have h := gap_tensor_vs_full s ⊤ r
  rw [Mor.push_top, r.proj_epic.range, rk_tensor_full, gap, rk_tensor_full] at h
  rw [sub_eq_iff_eq_add', eq_comm, ← eq_sub_iff_add_eq] at h
  rw [h, Sb.rk_eq, eq_sub_iff_add_eq.mpr ((len C).sb_add_quot s)]
  rw [← vol_prof, ← vol_prof (s.quot ⊗ₒ Y), ← vol_prof (X ⊗ₒ r.quot),
      ← vol_prof (s.quot ⊗ₒ r.quot), ← vol_prof X, ← vol_prof s.quot]
  simp only [← integral_sub' (integrable_prof _) (integrable_prof _)]
  rw [← integral_sub ((integrable_prof _).sub (integrable_prof _))
      ((integrable_prof _).sub (integrable_prof _)), ← integral_mul_const]
  apply integral_mono (((integrable_prof _).sub (integrable_prof _)).sub
      ((integrable_prof _).sub (integrable_prof _)))
    (((integrable_prof _).sub (integrable_prof _)).mul_const _)
  intro t
  simp only [Pi.sub_apply, profile_tensor_scalar]
  have hX := sub_nonneg.mpr ((len C).profile_quot s t)
  linarith only [mul_le_mul_of_nonneg_left (profile_quot_drop r t) hX]

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
