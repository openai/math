module

public import OAI.NumberTheory.Langlands.Wires.ThroughBasic

import OAI.NumberTheory.Langlands.DepthFlat
import OAI.NumberTheory.Langlands.Length.Sec
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-!
# Matrix image, delay, reach

Two rank-length identities use flatness of both endpoints. At shorter
width t the kernel length is the prefix length h(t) of the current
kernel, and likewise cokernel. A depth d is *reached* if the image contains
that depth at all widths, equivalently some width > max d 0.
-/

@[expose] public section

namespace OAI.NumberTheory.Langlands.Wires

open scoped Ac
open Depths

universe u
variable {N C : Ac.{u}} [Abel C] [Depths C] [Measured C] (W : Wires N C)
variable {X Y Z : N} {t s d e : ℝ}

def Delay (f : W.Mat X Y) (t : ℝ) : Prop := W.coeff f t = 0

def Reaches (f : W.Mat X Y) (t : ℝ) : Prop :=
  ∀ d, D t (W.eval d Y) ≤ (W.coeff f d).range

/-- Depths complement each other, even outside the window (clamping both). -/
theorem D_eval (d : ℝ) (X : N) (t : ℝ) :
    D t (W.eval d X) = K (d-t) (W.eval d X) :=
  have := W.balanced
  (W.flat_eval d X).D_eq (len_faithful C) t

theorem K_eval (d : ℝ) (X : N) (t : ℝ) :
    K t (W.eval d X) = D (d-t) (W.eval d X) := by
  rw [D_eval, sub_sub_cancel]

theorem push_range (f : W.Mat X Y) (h : t ≤ d) :
    (W.down h Y).push (W.coeff f d).range = (W.coeff f t).range := by
  rw [← Mor.range_seq, coeff_down, (W.down_epic h X).range_seq]

/-- Image of a subobject on top restriction. -/
theorem sb_down (S : Sb (W.eval d X)) (h : t ≤ d) :
    (len C).sb ((W.down h X).push S) = (len C).sb (D (d-t) S.obj) := by
  have := W.balanced
  have g := (len C).ker_add_rk (S.incl ≫ₐ W.down h X)
  rw [Mor.ker_seq, down_ker, D_eval, pull_K _ S.incl_monic, Length.sb_K,
    Length.rk_incl_seq] at g
  rw [Length.sb_D]
  exact eq_sub_of_add_eq' g

theorem h_quot (S : Sb (W.eval d X)) (h : t ≤ d) :
    (len C).h S.quot t = max t 0 * W.rank X - (len C).sb ((W.down h X).push S) := by
  have := W.balanced
  rw [sb_down, Length.sb_D]
  have g := (len C).h_exact_T S.short.exact S.proj_epic t
  rw [h_eval, min_eq_left h, Length.rk_Tmap, D_eval,
    pull_K _ S.incl_monic, Length.sb_K] at g
  exact eq_sub_of_add_eq' g.symm

theorem sb_D_range (f : W.Mat X Y) (h : t ≤ d) :
    (len C).sb (D (d-t) (W.coeff f d).range.obj) = W.crk t f := by
  rw [← sb_down _ _ h, push_range]
  rfl

theorem h_coker (f : W.Mat X Y) (h : t ≤ d) :
    (len C).h (W.coeff f d).range.quot t = max t 0 * W.rank Y - W.crk t f := by
  rw [h_quot _ _ h, push_range]
  rfl

theorem h_ker (f : W.Mat X Y) (h : t ≤ d) :
    (len C).h (W.coeff f d).ker.obj t = max t 0 * W.rank X - W.crk t f := by
  have := W.balanced
  have e := (W.coeff f d).short_factor
  have g := (len C).h_exact_K e.exact e.monic t
  rw [h_eval, min_eq_left h, Length.rk_Kmap, K_eval, push_D _ e.epic, sb_D_range _ _ h] at g
  exact eq_sub_of_add_eq g.symm

omit [Measured C] in
theorem _root_.OAI.NumberTheory.Langlands.Depths.D_le_iff {A : C} (S : Sb A) (t : ℝ) :
    D t A ≤ S ↔ Killed t S.quot := by
  rw [Killed, ← push_D _ S.proj_epic, ← le_bot_iff, Mor.push_le_iff, Mor.pull_bot, Sb.ker_proj]

theorem _root_.OAI.NumberTheory.Langlands.len_h_eq_iff (A : C) (t : ℝ) :
    (len C).h A t = len C A ↔ Killed t A := by
  refine ⟨fun h => Eq.symm ((len_faithful C).sb_eq bot_le ?_), (len C).h_killed⟩
  rw [Length.sb_D, Length.sb_bot, h, sub_self]

theorem _root_.OAI.NumberTheory.Langlands.Depths.Killed.of_plateau [(len C).Balanced]
    {A : C} (hk : Killed e A) (hd : max t 0 < d) (he : d ≤ e)
    (h : (len C).h A t = (len C).h A d) : Killed t A := by
  have ht := (le_max_right t 0)
  have g : (len C).h A t = (len C).h A (max t 0) :=
    le_antisymm ((len C).h_mono A (le_max_left ..))
      (((len C).h_mono A hd.le).trans_eq h.symm)
  have hb := (len C).h_chord A ht hd.le he
  rw [← h, g] at hb
  have z := nonpos_of_mul_nonpos_left (nonpos_of_add_le_right hb) (sub_pos.mpr hd)
  have z' := le_antisymm z ((len C).sec_nonneg A (hd.le.trans he))
  have hm := (len C).sec_mul A (max t 0) e
  rw [z', zero_mul, ← g, (len C).h_killed hk] at hm
  exact (len_h_eq_iff ..).mp ((sub_eq_zero.mp hm.symm).symm)

theorem reaches_of {f : W.Mat X Y} (hd : max t 0 < d)
    (h : D t (W.eval d Y) ≤ (W.coeff f d).range) : W.Reaches f t := by
  intro e
  rcases le_total e d with he|he
  · rw [← push_D _ (W.down_epic he Y), ← push_range _ _ he]
    exact (W.down he Y).push_mono h
  · have := W.balanced
    rw [D_le_iff] at h ⊢
    have ht := (le_max_left t 0).trans hd.le
    apply Killed.of_plateau ((W.killed_eval e Y).quot _) hd he
    rw [W.h_coker _ (ht.trans he), W.h_coker _ he, ← W.h_coker _ ht,
      ← W.h_coker _ le_rfl, (len C).h_killed h, (len C).h_killed (h.mono ht)]

variable {W} {f : W.Mat X Y}

theorem Reaches.mono (h : W.Reaches f s) (ht : s ≤ t) : W.Reaches f t :=
  fun d => (D_anti ht _).trans (h d)

theorem Reaches.coker (h : W.Reaches f t) (d : ℝ) : Killed t (W.coeff f d).range.quot :=
  (D_le_iff ..).mp (h d)

theorem Reaches.saturated (h : W.Reaches f t) (hd : t ≤ d) (he : d ≤ e) :
    (W.down he Y).pull (W.coeff f d).range = (W.coeff f e).range := by
  rw [← push_range _ _ he, Mor.pull_push, down_ker]
  exact sup_eq_left.mpr (h.mono hd e)

theorem Reaches.crk_sub (h : W.Reaches f t) (hd : t ≤ d) :
    W.crk d f - W.crk t f = (max d 0 - max t 0) * W.rank Y := by
  have ho := (len C).h_killed (h.coker d)
  rw [← (len C).h_killed ((h.coker d).mono hd), h_coker _ _ hd, h_coker _ _ le_rfl] at ho
  rw [sub_mul]
  linarith only [ho]

theorem Reaches.rank_le (h : W.Reaches f t) : W.rank Y ≤ W.rank X := by
  obtain ⟨d, hd⟩ := exists_gt (max t 0)
  have ht := (le_max_left t 0).trans hd.le
  have g := (len C).h_mono (W.coeff f d).ker.obj ht
  rw [h_ker _ _ ht, h_ker _ _ le_rfl] at g
  have hpos : max t 0 < max d 0 := hd.trans_le (le_max_left ..)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hpos)
  rw [← h.crk_sub ht, sub_mul]
  linarith only [g]

/-- If rank is the same, the kernel dies in depth t too. -/
theorem Reaches.ker (h : W.Reaches f t) (hr : W.rank X = W.rank Y) (d : ℝ) :
    Killed t (W.coeff f d).ker.obj := by
  have kd := (W.killed_eval d X).sub (W.coeff f d).ker
  rcases le_total d t with hd|hd
  · exact kd.mono hd
  rw [← len_h_eq_iff, ← (len C).h_killed kd, h_ker _ _ hd, h_ker _ _ le_rfl, hr]
  linarith only [h.crk_sub hd]

theorem Reaches.ker_le (h : W.Reaches f t) (hr : W.rank X = W.rank Y) (d : ℝ) :
    (W.coeff f d).ker ≤ K t (W.eval d X) :=
  (le_K_iff ..).mpr (h.ker hr d)

theorem delay_iff (hd : t ≤ d) :
    W.Delay f t ↔ (W.coeff f d).range ≤ D t (W.eval d Y) := by
  rw [← down_ker _ hd, Mor.range_le_ker_iff, coeff_down, Delay,
    ← (W.down_epic hd X).cancel, Mor.seq_zero]

theorem Delay.mono (h : W.Delay f t) (hs : s ≤ t) : W.Delay f s := by
  rw [Delay, ← res_coeff _ hs, show W.coeff f t = 0 from h, res_zero]

theorem delay_nonpos (ht : t ≤ 0) : W.Delay f t := by
  rw [delay_iff le_rfl, D_nonpos ht]
  exact le_top

theorem Delay.range_le (h : W.Delay f t) (d : ℝ) :
    (W.coeff f d).range ≤ D t (W.eval d Y) := by
  rcases le_total t d with ht|ht
  · exact (delay_iff ht).mp h
  · rw [show W.coeff f d = 0 from h.mono ht, Mor.range_zero]
    exact bot_le

theorem Delay.le_ker (h : W.Delay f t) (d : ℝ) :
    K t (W.eval d X) ≤ (W.coeff f d).ker := by
  have ht : Killed (d-t) (W.coeff f d).range.obj :=
    (le_K_iff ..).mp ((h.range_le d).trans_eq (W.D_eval ..))
  rw [K_eval, ← Mor.ker_factor]
  exact ht.le_ker _

theorem Delay.seq {g : W.Mat Y Z} (hf : W.Delay f s) (hg : W.Delay g t) :
    W.Delay (f ≫ₐ g) (s+t) := by
  rw [Delay, coeff_seq, ← Mor.range_le_ker_iff]
  have h := hf.range_le (s+t)
  rw [D_eval, add_sub_cancel_left] at h
  exact h.trans (hg.le_ker _)

/-- Cancel on the right of a reaching matrix by paying reach depth. -/
theorem Reaches.delay_right (h : W.Reaches f t) {g : W.Mat Y Z}
    (ht : 0 ≤ t) (hfg : W.Delay (f ≫ₐ g) (s+t)) : W.Delay g s := by
  rw [Delay, coeff_seq, ← Mor.range_le_ker_iff] at hfg
  rw [delay_iff (show s ≤ s+t by linarith), D_eval, add_sub_cancel_left, le_K_iff,
    ← push_D _ (W.coeff g (s+t)).factor_epic, ← le_bot_iff,
    Mor.push_le_iff, Mor.pull_bot, Mor.ker_factor]
  exact (h _).trans hfg

theorem Reaches.delay_left (h : W.Reaches f t) (hr : W.rank X = W.rank Y)
    {g : W.Mat Z X} (ht : 0 ≤ t) (hgf : W.Delay (g ≫ₐ f) (s+t)) : W.Delay g s := by
  rw [Delay, coeff_seq, ← Mor.range_le_ker_iff] at hgf
  rw [delay_iff (show s ≤ s+t by linarith), D_eval, add_sub_cancel_left]
  exact hgf.trans (h.ker_le hr _)

omit [Measured C] in
theorem _root_.OAI.NumberTheory.Langlands.Depths.D_add_le_push {A B : C} {g : Mor A B} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (h : D t B ≤ g.range) : D (s+t) B ≤ g.push (D s A) := by
  rw [← g.factor_incl, Mor.seq_push, push_D _ g.factor_epic, D_add hs ht,
    ← Sb.ofLE_incl h, Mor.seq_push]
  apply g.range.incl.push_mono
  rw [Mor.push_le_iff]
  exact sends_D _ _

theorem Reaches.seq {g : W.Mat Y Z} (hf : W.Reaches f s) (hg : W.Reaches g t)
    (hs : 0 ≤ s) (ht : 0 ≤ t) : W.Reaches (f ≫ₐ g) (s+t) := by
  intro d
  rw [coeff_seq, Mor.range_seq]
  exact (D_add_le_push hs ht (hg d)).trans ((W.coeff g d).push_mono (hf d))

theorem Reaches.cancel (h : W.Reaches f t) {g k : W.Mat Y Z}
    (eq : f ≫ₐ g = f ≫ₐ k) : g = k := by
  rw [← sub_eq_zero]
  apply W.coeff_ext; intro s
  rw [coeff_zero]
  apply (h.mono (le_max_left t 0)).delay_right (le_max_right ..)
  rw [Mor.seq_sub, eq, sub_self, Delay, coeff_zero]

theorem Reaches.cancel_left (h : W.Reaches f t) (hr : W.rank X = W.rank Y)
    {g k : W.Mat Z X} (eq : g ≫ₐ f = k ≫ₐ f) : g = k := by
  rw [← sub_eq_zero]
  apply W.coeff_ext; intro s
  rw [coeff_zero]
  apply (h.mono (le_max_left t 0)).delay_left hr (le_max_right ..)
  rw [Mor.sub_seq, eq, sub_self, Delay, coeff_zero]

end OAI.NumberTheory.Langlands.Wires
