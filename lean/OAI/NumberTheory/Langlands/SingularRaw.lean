module

public import OAI.NumberTheory.Langlands.BF.BFBound
public import OAI.NumberTheory.Langlands.Length.ProfileDefs
public import Mathlib.Analysis.Convex.Function
import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.Length.LengthBasic
import OAI.CategoryTheory.Langlands.FBWin
import OAI.NumberTheory.Langlands.Length.WinLength
import Mathlib.Analysis.Convex.Slope
import OAI.NumberTheory.Langlands.Length.Short
import OAI.NumberTheory.Langlands.Length.WinProfile

/-!
# Raw singular call of a bounded arrow

Direct window expression for the call, independent of the chosen bound.
Rank interception gives the triangle. For convexity, the drop over a
positive shift is precisely the cumulative profile of the image in
any window computing the first value.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands

open Set
open scoped Ac

variable {C : Ac} [Abel C]

lemma Length.rk_intercept (ℓ : Length C ℝ) {X Y Z I P : C}
    (f : Mor X Y) (g : Mor Y Z) {i : Mor I Y} {p : Mor Y P} (e : ExactA i p) :
    ℓ.rk (f ≫ₐ g) ≤ ℓ.rk (f ≫ₐ p) + ℓ.rk (i ≫ₐ g) := by
  have h : ℓ.sb (f.range ⊓ p.ker) ≤ ℓ.rk (i ≫ₐ g) + ℓ.sb (f.range ⊓ g.ker) := by
    rw [← ℓ.sb_push_add g (f.range ⊓ p.ker)]
    apply add_le_add
    · rw [Length.rk, Mor.range_seq, ExactA.iff_range.mp e]
      exact ℓ.sb_mono (g.push_mono inf_le_right)
    · exact ℓ.sb_mono (inf_le_inf inf_le_left le_rfl)
  linarith [ℓ.rk_seq_add f g, ℓ.rk_seq_add f p]

variable [TauDepth C] (ℓ : Length C ℝ)

lemma Length.h_range {X Y : C} (f : Mor X Y) (t : ℝ) :
    ℓ.h f.range.obj t = ℓ.rk f - ℓ.rk (f ≫ₐ tau t _) := by
  have h := ℓ.sb_D_add_h f.range.obj t
  rw [← tau_range, ← Length.rk, ← ℓ.rk_seq_monic _ f.range.incl_monic,
    tau_nat, ← ℓ.rk_epic_seq f.factor_epic, ← Mor.seq_assoc, f.factor_incl] at h
  exact eq_sub_of_add_eq' h

namespace BF

open CategoryTheory.Langlands

variable {A B D : FB C}

private lemma rk_tau (f : Mor A B) {x y t : ℝ} (h : x ≤ y) (e : y-x=t) :
    ℓ.rk ((win y).map f ≫ₐ tau t _) = ℓ.rk ((win x).map f) := by
  rw [← e, ← down_up B h, ← Mor.seq_assoc, Length.rk_seq_monic _ _ (monic_up ..),
    ← down_nat, Length.rk_epic_seq _ (epic_down _ _)]

private lemma rk_split (f : Mor A B) (g : Mor B D) {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    ℓ.rk ((win (x+y)).map (f ≫ₐ g)) ≤ ℓ.rk ((win x).map f) + ℓ.rk ((win y).map g) := by
  rw [AF.map_seq]
  refine (ℓ.rk_intercept _ _ (exact_tau_down B (show x ≤ x+y by linarith))).trans ?_
  rw [← down_nat, Length.rk_epic_seq _ (epic_down _ _), tau_nat,
    rk_tau _ _ (show y ≤ x+y by linarith) (by ring)]

variable {f g : Mor (bd C A) (bd C B)} {a b t : ℝ}

private lemma compare (ha : Bound f a) (hb : Bound f b) (h : a ≤ b) :
    ℓ.rk ((win (a-t)).map ha.lift) = ℓ.rk ((win (b-t)).map hb.lift) := by
  have e : hb.lift = ha.lift ≫ₐ tau (b-a) B := by
    rw [hb.lift_eq, AF.map_seq, bd_tau, ha.bd_lift, Mor.seq_assoc,
      ← tauIso_hom (sub_nonneg.mpr h), ← IsoA.trans_hom, ← tauIso_add, add_sub_cancel]
  rw [e, AF.map_seq, FB.win_tau]
  exact (rk_tau _ _ (by linarith) (by ring)).symm

/-- Call via any sufficiently wide window. -/
def rawCall (f : Mor (bd C A) (bd C B)) (t : ℝ) : ℝ :=
  let b := exists_bound f
  ℓ.rk ((win (b.choose-t)).map b.choose_spec.lift)

lemma raw_eq (hb : Bound f b) (t) : rawCall ℓ f t = ℓ.rk ((win (b-t)).map hb.lift) := by
  let h := exists_bound f
  rcases le_total h.choose b with e | e
  · exact compare _ h.choose_spec hb e
  · exact (compare _ hb h.choose_spec e).symm

lemma raw_window (f : Mor (bd C A) (bd C B)) (b : ℝ) (u : Mor A B)
    (e : (bd C).map u = f ≫ₐ (tauIso b _).hom) (t : ℝ) :
    rawCall ℓ f t = ℓ.rk ((win (b-t)).map u) := by
  have h : Bound f b := ⟨_, e⟩
  rw [raw_eq ℓ h, (h.lift_eq _).mpr e]

lemma raw_bd (u : Mor A B) (t : ℝ) :
    rawCall ℓ ((bd C).map u) t = ℓ.rk ((win (-t)).map u) := by
  rw [raw_window _ _ 0 u (by simp), zero_sub]

lemma raw_aid (A : FB C) (t : ℝ) :
    rawCall ℓ (aid (bd C A)) t = max (-t) 0 * ℓ (win 1 A) := by
  rw [← (bd C).map_aid A, raw_bd, AF.map_aid, Length.rk_aid, Length.win_eq]

lemma raw_nonneg (f : Mor (bd C A) (bd C B)) (t : ℝ) : 0 ≤ rawCall ℓ f t :=
  ℓ.rk_nonneg _

lemma raw_ceiling (hb : Bound f b) (h : b ≤ t) : rawCall ℓ f t = 0 := by
  refine le_antisymm ?_ (raw_nonneg ..)
  rw [raw_eq ℓ hb]
  refine (ℓ.rk_le_src _).trans ?_
  rw [ℓ.win_eq, max_eq_right (sub_nonpos.mpr h), zero_mul]

lemma raw_zero (A B : FB C) (t : ℝ) :
    rawCall ℓ (0 : Mor (bd C A) (bd C B)) t = 0 :=
  raw_ceiling ℓ (bound_zero _ _ _) le_rfl

lemma raw_neg (f : Mor (bd C A) (bd C B)) (t : ℝ) :
    rawCall ℓ (-f) t = rawCall ℓ f t := by
  obtain ⟨b, hb⟩ := exists_bound f
  rw [raw_eq ℓ hb, raw_window _ _ b (-hb.lift) (by rw [AF.map_neg, hb.bd_lift, Mor.neg_seq]),
    AF.map_neg, Length.rk_neg]

lemma raw_shift (f : Mor (bd C A) (bd C B)) (s t : ℝ) :
    rawCall ℓ (f ≫ₐ (tauIso s _).hom) t = rawCall ℓ f (t+s) := by
  obtain ⟨b, hb⟩ := exists_bound f
  rw [raw_eq ℓ hb, raw_window ℓ _ (b-s) hb.lift, show b-s-t = b-(t+s) by ring]
  rw [hb.bd_lift, Mor.seq_assoc, ← IsoA.trans_hom, ← tauIso_add, add_sub_cancel]

lemma raw_add (f g : Mor (bd C A) (bd C B)) (t : ℝ) :
    rawCall ℓ (f+g) t ≤ rawCall ℓ f t + rawCall ℓ g t := by
  obtain ⟨a, ha⟩ := exists_bound f
  obtain ⟨b, le, hb⟩ := exists_bound_ge g a
  have ha := ha.mono le
  rw [raw_eq ℓ ha, raw_eq ℓ hb, raw_window _ _ b (ha.lift + hb.lift), AF.map_add]
  · exact ℓ.rk_add_le ..
  · rw [AF.map_add, ha.bd_lift, hb.bd_lift, Mor.add_seq]

private lemma lift_prod {g : Mor (bd C B) (bd C D)} (ha : Bound f a) (hb : Bound g b) :
    (bd C).map (ha.lift ≫ₐ hb.lift) = (f ≫ₐ g) ≫ₐ (tauIso (a+b) _).hom := by
  rw [AF.map_seq, ha.bd_lift, hb.bd_lift, Mor.seq_assoc, raₐ% (tauIso_nat a g),
    tauIso_add, IsoA.trans_hom, Mor.seq_assoc]

lemma raw_seq (f : Mor (bd C A) (bd C B)) (g : Mor (bd C B) (bd C D)) (s t : ℝ) :
    rawCall ℓ (f ≫ₐ g) (s+t) ≤ rawCall ℓ f s + rawCall ℓ g t := by
  obtain ⟨a, hs, ha⟩ := exists_bound_ge f s
  obtain ⟨b, ht, hb⟩ := exists_bound_ge g t
  rw [raw_eq ℓ ha, raw_eq ℓ hb, raw_window _ _ (a+b) _ (lift_prod ha hb),
    show a+b-(s+t) = a-s+(b-t) by ring]
  exact rk_split _ _ _ (sub_nonneg.mpr hs) (sub_nonneg.mpr ht)

lemma raw_antitone (f : Mor (bd C A) (bd C B)) : Antitone (rawCall ℓ f) := by
  intro s t h
  have a := raw_seq ℓ f (aid (bd C B)) s (t-s)
  rwa [Mor.seq_aid, add_sub_cancel, raw_aid, max_eq_right (by linarith), zero_mul, add_zero] at a

lemma raw_slope (f : Mor (bd C A) (bd C B)) {s t} (h : s ≤ t) :
    rawCall ℓ f s - rawCall ℓ f t ≤ (t-s) * ℓ (win 1 B) := by
  have a := raw_seq ℓ f (aid (bd C B)) t (s-t)
  rwa [Mor.seq_aid, add_sub_cancel, raw_aid, neg_sub, max_eq_left (sub_nonneg.mpr h),
    ← sub_le_iff_le_add'] at a

/-- Cumulative profile of the image = drop to any later strike. -/
lemma h_image (u : Mor A B) (e : (bd C).map u = f ≫ₐ (tauIso b _).hom)
    (s) {t} (h : 0 ≤ t) :
    ℓ.h (((win (b-s)).map u).range.obj) t = rawCall ℓ f s - rawCall ℓ f (s+t) := by
  rw [ℓ.h_range, raw_window ℓ _ _ _ e, raw_window ℓ _ _ _ e,
    rk_tau _ _ (show b-(s+t) ≤ b-s by linarith) (by ring)]

lemma raw_convex (f : Mor (bd C A) (bd C B)) :
    ConvexOn ℝ univ (rawCall ℓ f) := by
  apply convexOn_of_slope_mono_adjacent convex_univ
  intro x y z _ _ hx hy
  obtain ⟨b, u, e⟩ := exists_bound f
  have h : 0 < y-x := by linarith
  have k : y-x < z-x := by linarith
  have := ℓ.balanced_of_tau
  have m := ℓ.sec_anti ((win (b-x)).map u).range.obj le_rfl h k h.le k.le
  rw [Length.sec, Length.sec, Length.h_zero, h_image ℓ u e x h.le, add_sub_cancel,
    h_image ℓ u e x (h.trans k).le, add_sub_cancel, sub_sub_sub_cancel_left,
    sub_zero, sub_zero, sub_sub_sub_cancel_right] at m
  rwa [← neg_le_neg_iff, ← neg_div, neg_sub, ← neg_div, neg_sub]

lemma h_coker (u : Mor A B) (e : (bd C).map u = f ≫ₐ (tauIso b _).hom)
    {t d} (ht : 0 ≤ t) (h : t ≤ d) :
    ℓ.h (((win d).map u).range.quot) t =
      t * ℓ (win 1 B) - rawCall ℓ f (b-t) := by
  have hT : ℓ.rk (Depths.Tmap t ((win d).map u)) = rawCall ℓ f (b-t) := by
    trans ℓ.rk ((win d).map u ≫ₐ down B h)
    · rw [Length.rk_Tmap, ← (tailProj_down B h).ker, ← Mor.ker_seq]
      exact (sub_eq_of_eq_add' (ℓ.ker_add_rk _).symm)
    · rw [← down_nat, Length.rk_epic_seq _ (epic_down _ _), raw_window ℓ _ _ _ e,
        sub_sub_cancel]
  have ex : ExactA ((win d).map u) (((win d).map u).range.proj) :=
    ExactA.iff_range.mpr (Sb.ker_proj _).symm
  have hu := ℓ.h_exact_T ex (Sb.proj_epic _) t
  rw [hT, Length.h_win, min_eq_left h, max_eq_left ht] at hu
  exact eq_sub_of_add_eq' hu.symm

lemma raw_slope_factor (f : Mor (bd C A) (bd C B)) (g : Mor (bd C B) (bd C D))
    {s t} (h : s ≤ t) :
    rawCall ℓ (f ≫ₐ g) s - rawCall ℓ (f ≫ₐ g) t ≤ (t-s) * ℓ (win 1 B) := by
  obtain ⟨a, ha⟩ := exists_bound f
  obtain ⟨b, hb⟩ := exists_bound g
  have hm := h_image ℓ _ (lift_prod ha hb) s (sub_nonneg.mpr h)
  rw [add_sub_cancel, AF.map_seq] at hm
  rw [← hm]
  have := ℓ.balanced_of_tau
  refine (ℓ.h_monic (Sb.ofLE_monic (Mor.range_seq_le _ _)) _).trans ?_
  refine (ℓ.h_epic (Mor.factor_epic _) _).trans ?_
  rw [ℓ.h_win]
  exact mul_le_mul_of_nonneg_right (max_le (min_le_left ..) (sub_nonneg.mpr h)) (ℓ.nonneg _)

end BF
end OAI.NumberTheory.Langlands
