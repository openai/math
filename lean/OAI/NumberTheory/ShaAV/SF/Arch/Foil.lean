module

public import OAI.NumberTheory.ShaAV.SF.Arch.ImageTor
public import OAI.NumberTheory.ShaAV.SF.Arch.DescentStep

/- Modified from ShaFiniteness.Arch.Foil; see also credits in ShaFiniteness. -/

/-!
# The tapered comparator
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable (u : ParamV)

@[money_unfold] def bevelV := (2*C0) / rowsV u

lemma bevel_posV : 0 < bevelV u := by money

def ribbonV := Levels.uniform (rowsV u) (-C0) (bevelV u) (bevel_posV u)

lemma ribbon_loV : (ribbonV u).lo = -C0 := Levels.uniform_lo ..

lemma ribbon_hiV : (ribbonV u).hi = C0 := by
  rw [ribbonV, Levels.uniform_hi, bevelV]
  have : (rowsV u : ℝ) ≠ 0 := by money
  field_simp
  ring

lemma ribbon_meshV : (ribbonV u).mesh ≤ bevelV u :=
  Levels.mesh_le _ (bevel_posV u).le fun _ => (Levels.uniform_jump ..).le

lemma ribbon_valV (i : Fin (ribbonV u).n) :
    ribbonV u i.succ = C0 - i.rev.val * bevelV u := by
  nth_rw 1 [← ribbon_hiV u]
  change -C0 + i.succ.val * bevelV u = -C0 + rowsV u * bevelV u - _
  have hi : i.rev.val + i.succ.val = rowsV u := by
    change _ = (ribbonV u).n
    rw [Fin.val_rev, Fin.val_succ]
    omega
  rw [show (rowsV u : ℝ) = i.rev.val + (i.succ.val : ℝ) by exact_mod_cast hi.symm]
  ring

namespace Canvas

variable {u} [FlagTheory.{1}]
    {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) {M : Type}

def stripCutV (m : Meter (F t.Cut)) (l : LayoutV u M) (i : Fin (ribbonV u).n) :=
  c.taper (rowsV u) i.rev.val (cut (c.photoV m l) (ribbonV u i.succ))

def foilV (m : Meter (F t.Cut)) (l : LayoutV u M) :=
  (ribbonV u).flagF (c.stripCutV m l)

variable (l : LayoutV u M)

lemma ribbon_supportsV : (ribbonV u).Supports (c.foilV m l) :=
  (ribbonV u).supports_flag _

lemma cap_foilV : InCap (-C0) C0 (c.foilV m l) := by
  simpa only [ribbon_loV,ribbon_hiV] using (c.ribbon_supportsV l (m := m)).cap

include hm

lemma stripCut_antiV : Antitone (c.stripCutV m l) := by
  intro i j hij
  refine c.taper_mono (antitone_cut _ ((ribbonV u).strictMono.monotone
    (Fin.succ_le_succ_iff.mpr hij))) (by rw [Fin.val_rev,Fin.val_rev]; omega) ?_
  exact c.back_imageV hm (orbit_centerV l) _ _

lemma cut_foilV (i) :
    cut (c.foilV m l) (ribbonV u i.succ) = c.stripCutV m l i :=
  (ribbonV u).cut_flag (c.stripCut_antiV hm l) i

lemma stable_foilV {f : D.script.R} (hf : f.Good D.n) (hz : f.cost D.n ≤ 0)
    (h : ∀ r, t.Stable f (cut (c.photoV m l) r)) :
    ∀ r, t.Stable f (cut (c.foilV m l) r) := by
  refine (c.ribbon_supportsV l).cases_cut (t.stable_top _) (t.stable_bot _) ?_
  intro i
  rw [c.cut_foilV hm]
  exact c.stable_taper hf hz (i.rev.isLt.le.trans (rows_leV u)) (h _)

lemma symmetric_foilV : Symmetric t l.y.bits (c.foilV m l) where
  gate _ hg := c.stable_foilV hm l (Op.good_gate _) (Op.cost_gate ..).le
    (c.gate_imageV hm (orbit_centerV l) (center_depV ..) hg)
  pure _ hf hz hp := c.stable_foilV hm l hf hz (c.pure_imageV hm (orbit_centerV l) hf hp hz)

lemma taper_cutV {r : ℝ} (h : -C0 < r) (h' : r ≤ C0) :
    ∃ (a : ℝ) (p : ℕ), cut (c.foilV m l) r =
        c.taper (rowsV u) p (cut (c.photoV m l) a) ∧
      p ≤ rowsV u ∧ a = C0 - p * bevelV u ∧ r ≤ a ∧ a ≤ r + bevelV u := by
  obtain ⟨i,hil,hir⟩ := (ribbonV u).exists_Ioc (by rwa [ribbon_loV]) (by rwa [ribbon_hiV])
    (t := r)
  rw [(c.ribbon_supportsV l).gap i hil hir,c.cut_foilV hm]
  refine ⟨_,_,rfl,i.rev.isLt.le,ribbon_valV u i,hir,?_⟩
  linarith only [hil,(show _ - _ ≤ _ from ((ribbonV u).jump_le i).trans (ribbon_meshV u))]

lemma dist_foilV : dist (c.foilV m l) (clip (c.photoV m l) (-C0) C0) ≤ seedErrV u := by
  have hl : -C0 ≤ C0 := neg_le_self (by money)
  refine (dist_of_cuts hl (c.cap_foilV l) (inCap_clip _ hl)
    (ε := rowsV u / (cellsV u : ℝ) + bevelV u) ?_).trans ?_
  · intro r hr
    obtain ⟨a,p,e,hp,-,ha,h'⟩ := c.taper_cutV hm l hr.1 hr.2
    rw [e,cut_clip,if_neg hr.1.not_ge, if_pos hr.2]
    refine (dist_triangle _ (cut (c.photoV m l) a) _).trans (add_le_add
      (c.dist_taper (rows_leV u) hp (c.back_imageV hm (orbit_centerV l) ..)) ?_)
    rw [dist_comm]
    exact (gaussian_cut_lip (v := 2) (by norm_num) (c.law_imageV hm (orbit_centerV l))
      ha).trans (by linarith only [h'])
  · rw [sub_neg_eq_add]
    money only

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
