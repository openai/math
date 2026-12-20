module

public import OAI.NumberTheory.ShaAV.SF.Arch.ImageTor

/- Modified from ShaFiniteness.Arch.Focus; see also credits in ShaFiniteness. -/

/-!
# Shift absorption by zoom

Compare coarse readings with the finer grid `seedGridV`.
The variance difference pays for changing resolutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj ParamV ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : ParamV} {D : ActDataV u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cellsV u) (widthV u s)) (J : ArchKitV D.arena)

namespace Canvas

def focusV (m : Meter (F t.Cut)) (x : D.View → TapeBits → u.Grid u.D) :=
  c.prism.blocks.mix fun v => m.f u.base (binV (seedGrid_dvdV u) (D.lens v) (x v))

include hm

lemma dist_focusV {x : D.View → TapeBits → u.Grid u.D}
    (hx : ∀ v, OrbitV (seedGrid_dvdV u) (x v)) :
    dist (c.prism.blocks.mix (fun v => pixelV m (x v) v)) (c.focusV m x) ≤ seedErrV u := by
  apply le_of_sq_le_sq _ (by money only)
  rw [dist_comm,focusV]
  simp only [pixelV]
  rw [(c.prism_splitsV hm).dist_mix_f_sq u.base (fun v => (hx v).bin_balanced _)
    (fun v => ((hx v).mono (dvd_seedGridV u)).bin_balanced _)
    (fun v => bin_finerV (dvd_seedGridV u) _ _ (x v)),
    t.rate_cut,one_mul,grid_logV,grid_logV,← mul_sub]
  exact variance_gapV u

lemma dist_image_focusV {x : TapeBits → u.Grid u.D} (hx : OrbitV (seedGrid_dvdV u) x) :
    dist (c.imageV m x) (c.focusV m (fun _ => x)) ≤ seedErrV u :=
  c.dist_focusV hm (fun _ => hx)

variable {M : Type} (l : LayoutV u M) {α : Type}

def twitchV (D : ActDataV u) (l : LayoutV u M) (f : M → u.Γ) (v : D.View) :=
  shiftCenterV D.arena l (roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ f)

lemma dist_twitchV (f : M → u.Γ) :
    dist (m.act (l.shift f) (c.photoV m l)) (c.focusV m (twitchV D l f)) ≤
      seedErrV u + seedErrV u := by
  let x := shiftCenterV D.arena l f
  have hx : OrbitV (dvd_refl u.D) x := shiftCenter_orbitV ..
  have hy (v) : OrbitV (dvd_refl u.D) (twitchV D l f v) := shiftCenter_orbitV ..
  have ea : m.act (l.shift f) (c.photoV m l) = c.imageV m x :=
    c.act_imageV hm (orbit_centerV l) _
  rw [ea]
  refine (dist_triangle ..).trans (add_le_add ?_
    (c.dist_focusV hm (fun v => (hy v).mono (seedGrid_dvdV u))))
  refine (dist_mixV hm (c.prism_splitsV hm)
    (fun v => (hx.mono (bins_dvdV u)).bin_balanced (D.lens v))
    (fun v => ((hy v).mono (bins_dvdV u)).bin_balanced (D.lens v))
    (fun v => hx.prob_ne_bin (bins_dvdV u) (D.lens v)
      (y := twitchV D l f v) (rounded_distV D.arena l (seedGrid_dvdV u) _ f))).trans ?_
  money (budget := 500000) only

lemma cadd_focusV (x : D.View → TapeBits → u.Grid u.D) (z : TapeBits → α) :
    cadd (c.focusV m x) (m.f u.base z) =
      c.prism.blocks.mix (fun v =>
        cadd (m.f u.base (binV (seedGrid_dvdV u) (D.lens v) (x v))) (m.f u.base z)) := by
  have h := c.prism_splitsV hm
  rw [Blocks.mix_cadd, (h.fits_f u.base z).mix_const]
  · rfl
  · exact fun _ => h.fits_f u.base _
  · exact fun _ => h.fits_f u.base _

variable (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.Γ)

include hq

lemma cadd_twitchV :
    cadd (c.focusV m (fun _ => centerV D.arena l)) (m.f u.base (q ∘ l.mark)) =
      cadd (c.focusV m (twitchV D l (a ∘ q))) (m.f u.base (q ∘ l.mark)) := by
  rw [c.cadd_focusV hm, c.cadd_focusV hm]
  refine congrArg _ (funext fun v => ?_)
  let shift := roundedV D.arena (seedGrid_dvdV u) (D.lens v) ∘ (a ∘ q)
  have hx := balanced_bin_jointV D.arena l (seedGrid_dvdV u) (D.lens v) hq
  have hy := balanced_shift_jointV D.arena l (seedGrid_dvdV u) (D.lens v) hq shift
  exact (m.f_prod u.base hx).symm.trans ((m.f_congr u.base hx hy
    (rounded_joint_iffV D.arena l (seedGrid_dvdV u) _ q a)).trans (m.f_prod u.base hy))

lemma absorbV {Y} (hy : dist (c.photoV m l) Y ≤ 4 * seedErrV u) :
    let H := cadd Y (m.f u.base (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fogV u := by
  let Z := m.f u.base (q ∘ l.mark)
  let g := l.shift (a ∘ q)
  have e : m.act g Z = Z :=
    (m.act_f_eq u.base hq g).trans (congrArg (m.f u.base) (funext fun _ => by simp [g]))
  have d (x y) : dist (cadd x Z) (cadd y Z) ≤ dist x y := by
    simpa using dist_cadd_le x Z y Z
  have d₁ := (c.dist_image_focusV hm
    ((center_orbitV D.arena l).mono (seedGrid_dvdV u)))
  have d₂ := c.dist_twitchV hm l (a ∘ q)
  have d₃ : dist (m.act g Y) (m.act g (c.photoV m l)) ≤ 4 * seedErrV u := by
    rw [Meter.act,dist_gateAct,dist_comm]
    exact hy
  show dist (m.act g (cadd Y Z)) (cadd Y Z) ≤ _
  rw [show m.act g (cadd Y Z) = cadd (m.act g Y) (m.act g Z) from gateAct_cadd .., e]
  let F := c.focusV m (fun _ => centerV D.arena l)
  have left : dist (cadd (m.act g Y) Z) (cadd F Z) ≤
      4 * seedErrV u + (seedErrV u + seedErrV u) := by
    dsimp only [F,Z]
    rw [c.cadd_twitchV hm l q hq a]
    exact (d ..).trans ((dist_triangle ..).trans (add_le_add d₃ d₂))
  have right : dist (cadd F Z) (cadd Y Z) ≤ seedErrV u + 4 * seedErrV u :=
    (d ..).trans ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le d₁) hy))
  exact (dist_triangle ..).trans ((add_le_add left right).trans (by money only))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
