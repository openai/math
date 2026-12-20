module

public import OAI.NumberTheory.ShaFiniteness.Arch.ImageTor
public import OAI.NumberTheory.ShaFiniteness.Arch.DescentStep
public import OAI.NumberTheory.ShaFiniteness.Flags.LevelsApprox

/-!
# The tapered comparator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon Jets


variable (u : Param)

@[money_unfold] def bevel := (2*C0) / rows u

lemma bevel_pos : 0 < bevel u := by money

def ribbon := Levels.uniform (rows u) (-C0) (bevel u) (bevel_pos u)

lemma ribbon_lo : (ribbon u).lo = -C0 := Levels.uniform_lo ..

lemma ribbon_hi : (ribbon u).hi = C0 := by
  rw [ribbon, Levels.uniform_hi, bevel]
  have : (rows u : ℝ) ≠ 0 := by money
  field_simp
  ring

lemma ribbon_mesh : (ribbon u).mesh ≤ bevel u :=
  Levels.mesh_le _ (bevel_pos u).le fun _ => (Levels.uniform_jump ..).le

lemma ribbon_val (i : Fin (ribbon u).n) :
    ribbon u i.succ = C0 - i.rev.val * bevel u := by
  nth_rw 1 [← ribbon_hi u]
  change -C0 + i.succ.val * bevel u = -C0 + rows u * bevel u - _
  have hi : i.rev.val + i.succ.val = rows u := by
    change _ = (ribbon u).n
    rw [Fin.val_rev, Fin.val_succ]
    omega
  rw [show (rows u : ℝ) = i.rev.val + (i.succ.val : ℝ) by exact_mod_cast hi.symm]
  ring


namespace Canvas

variable {u} [FlagTheory.{1}]
    {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cells u) (width u s)) {M : Type}

def stripCut (m : Meter (F t.Cut)) (l : Layout u M) (i : Fin (ribbon u).n) :=
  c.taper (rows u) i.rev.val (cut (c.photo m l) (ribbon u i.succ))

def foil (m : Meter (F t.Cut)) (l : Layout u M) :=
  (ribbon u).flagF (c.stripCut m l)

variable (l : Layout u M)

lemma ribbon_supports : (ribbon u).Supports (c.foil m l) :=
  (ribbon u).supports_flag _

lemma cap_foil : InCap (-C0) C0 (c.foil m l) := by
  simpa only [ribbon_lo,ribbon_hi] using (c.ribbon_supports l (m := m)).cap

include hm

lemma stripCut_anti : Antitone (c.stripCut m l) := by
  intro i j hij
  refine c.taper_mono (antitone_cut _ ((ribbon u).strictMono.monotone
    (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev]; omega) ?_
  exact c.back_image hm (orbit_center l) _ _

lemma cut_foil (i) :
    cut (c.foil m l) (ribbon u i.succ) = c.stripCut m l i :=
  (ribbon u).cut_flag (c.stripCut_anti hm l) i

lemma stable_foil {f : D.script.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
    (h : ∀ r, t.Stable f (cut (c.photo m l) r)) :
    ∀ r, t.Stable f (cut (c.foil m l) r) := by
  refine (c.ribbon_supports l).cases_cut (t.stable_top _) (t.stable_bot _) ?_
  intro i
  rw [c.cut_foil hm]
  exact c.stable_taper hf hz (i.rev.isLt.le.trans (rows_le u)) (h _)

lemma symmetric_foil : Symmetric t l.y.bits (c.foil m l) where
  gate _ hg := c.stable_foil hm l (Op.good_gate _) (Op.cost_gate ..).le
    (c.gate_image hm (orbit_center l) (center_dep ..) hg)
  pure _ hf hz hp := c.stable_foil hm l hf hz (c.pure_image hm (orbit_center l) hf hp hz)

lemma taper_cut {r : ℝ} (h : -C0 < r) (h' : r ≤ C0) :
    ∃ (a : ℝ) (p : ℕ), cut (c.foil m l) r =
        c.taper (rows u) p (cut (c.photo m l) a) ∧
      p ≤ rows u ∧ a = C0 - p * bevel u ∧ r ≤ a ∧ a ≤ r + bevel u := by
  obtain ⟨i,hil,hir⟩ := (ribbon u).exists_Ioc (by rwa [ribbon_lo]) (by rwa [ribbon_hi])
    (t := r)
  rw [(c.ribbon_supports l).gap i hil hir,c.cut_foil hm]
  refine ⟨_,_,rfl,i.rev.isLt.le,ribbon_val u i,hir,?_⟩
  linarith only [hil,(show _ - _ ≤ _ from ((ribbon u).jump_le i).trans (ribbon_mesh u))]

lemma dist_foil : dist (c.foil m l) (clip (c.photo m l) (-C0) C0) ≤ seedErr u := by
  have hl : -C0 ≤ C0 := neg_le_self (by money)
  refine (dist_of_cuts hl (c.cap_foil l) (inCap_clip _ hl)
    (ε := rows u / (cells u : ℝ) + bevel u) ?_).trans ?_
  · intro r hr
    obtain ⟨a,p,e,hp,-,ha,h'⟩ := c.taper_cut hm l hr.1 hr.2
    rw [e,cut_clip,ite_eq_right hr.1.not_ge, ite_eq_left hr.2]
    refine (dist_triangle _ (cut (c.photo m l) a) _).trans (add_le_add
      (c.dist_taper (rows_le u) hp (c.back_image hm (orbit_center l) ..)) ?_)
    rw [dist_comm]
    exact (gaussian_cut_lip (v := 2) (by norm_num) (c.law_image hm (orbit_center l))
      ha).trans (by linarith only [h'])
  · rw [sub_neg_eq_add]
    money only

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
