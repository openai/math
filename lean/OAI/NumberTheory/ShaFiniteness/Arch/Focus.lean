module

public import OAI.NumberTheory.ShaFiniteness.Arch.ImageTor

/-!
# Shift absorption by zoom

Compare coarse readings with the finer grid `seedGrid`.
The variance difference pays for changing resolutions.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Arch

open OAI.NumberTheory.RankCircuits EC NSA OAI.NumberTheory.HeckeWeil.AR Stage Obj Param ProbabilityTheory Photon Jets

variable [FlagTheory.{1}]
    {u : Param} {E : Geo} {D : ActData E u} {S : Square D.script}
    {t : Tape S} [t.Valid] {m : Meter (F t.Cut)} (hm : t.Calibrated m)
    {s : ℝ} (c : Canvas t (cells u) (width u s)) (J : ArchKit D.arena)

namespace Canvas

def focus (m : Meter (F t.Cut)) (x : D.View → TapeBits → Grid u.D) :=
  c.prism.blocks.mix fun v => m.f u (bin (seedGrid_dvd u) (D.lens v) (x v))

include hm

lemma dist_focus {x : D.View → TapeBits → Grid u.D}
    (hx : ∀ v, Orbit (seedGrid_dvd u) (x v)) :
    dist (c.prism.blocks.mix (fun v => pixel m (x v) v)) (c.focus m x) ≤ seedErr u := by
  apply le_of_sq_le_sq _ (by money only)
  rw [dist_comm,focus]
  simp only [pixel]
  rw [(c.prism_splits hm).dist_mix_f_sq u (fun v => (hx v).bin_balanced _)
    (fun v => ((hx v).mono (dvd_seedGrid u)).bin_balanced _)
    (fun v => bin_finer (dvd_seedGrid u) _ _ (x v)),
    t.rate_cut,one_mul,grid_log,grid_log,← mul_sub]
  exact variance_gap u

lemma dist_image_focus {x : TapeBits → Grid u.D} (hx : Orbit (seedGrid_dvd u) x) :
    dist (c.image m x) (c.focus m (fun _ => x)) ≤ seedErr u :=
  c.dist_focus hm (fun _ => hx)


variable {M : Type} (l : Layout u M) {α : Type}

def twitch (D : ActData E u) (l : Layout u M) (f : M → u.Γ) (v : D.View) :=
  shiftCenter D.arena l (rounded D.arena (seedGrid_dvd u) (D.lens v) ∘ f)

lemma dist_twitch (f : M → u.Γ) :
    dist (m.act (l.shift f) (c.photo m l)) (c.focus m (twitch D l f)) ≤
      seedErr u + seedErr u := by
  let x := shiftCenter D.arena l f
  have hx : Orbit (dvd_refl u.D) x := shiftCenter_orbit ..
  have hy (v) : Orbit (dvd_refl u.D) (twitch D l f v) := shiftCenter_orbit ..
  have ea : m.act (l.shift f) (c.photo m l) = c.image m x :=
    c.act_image hm (orbit_center l) _
  rw [ea]
  refine (dist_triangle ..).trans (add_le_add ?_
    (c.dist_focus hm (fun v => (hy v).mono (seedGrid_dvd u))))
  refine (dist_mix hm (c.prism_splits hm)
    (fun v => (hx.mono (bins_dvd u)).bin_balanced (D.lens v))
    (fun v => ((hy v).mono (bins_dvd u)).bin_balanced (D.lens v))
    (fun v => hx.prob_ne_bin (bins_dvd u) (D.lens v)
      (y := twitch D l f v) (rounded_dist D.arena l (seedGrid_dvd u) _ f))).trans ?_
  money only


lemma cadd_focus (x : D.View → TapeBits → Grid u.D) (z : TapeBits → α) :
    cadd (c.focus m x) (m.f u z) =
      c.prism.blocks.mix (fun v =>
        cadd (m.f u (bin (seedGrid_dvd u) (D.lens v) (x v))) (m.f u z)) := by
  have h := c.prism_splits hm
  rw [Blocks.mix_cadd, (h.fits_f u z).mix_const]
  · rfl
  · exact fun _ => h.fits_f u _
  · exact fun _ => h.fits_f u _

variable (q : M → α) (hq : Balanced (q ∘ l.mark)) (a : α → u.Γ)

include hq

lemma cadd_twitch :
    cadd (c.focus m (fun _ => center D.arena l)) (m.f u (q ∘ l.mark)) =
      cadd (c.focus m (twitch D l (a ∘ q))) (m.f u (q ∘ l.mark)) := by
  rw [c.cadd_focus hm, c.cadd_focus hm]
  refine congrArg _ (funext fun v => ?_)
  let shift := rounded D.arena (seedGrid_dvd u) (D.lens v) ∘ (a ∘ q)
  have hx := balanced_bin_joint D.arena l (seedGrid_dvd u) (D.lens v) hq
  have hy := balanced_shift_joint D.arena l (seedGrid_dvd u) (D.lens v) hq shift
  exact (m.f_prod u hx).symm.trans ((m.f_congr u hx hy
    (rounded_joint_iff D.arena l (seedGrid_dvd u) _ q a)).trans (m.f_prod u hy))

lemma absorb {Y} (hy : dist (c.photo m l) Y ≤ 4 * seedErr u) :
    let H := cadd Y (m.f u (q ∘ l.mark))
    dist (m.act (l.shift (a ∘ q)) H) H ≤ fog u := by
  let Z := m.f u (q ∘ l.mark)
  let g := l.shift (a ∘ q)
  have e : m.act g Z = Z :=
    (m.act_f_eq u hq g).trans (congrArg (m.f u) (funext fun _ => by simp [g]))
  have d (x y) : dist (cadd x Z) (cadd y Z) ≤ dist x y := by
    simpa using dist_cadd_le x Z y Z
  have d₁ := (c.dist_image_focus hm
    ((center_orbit D.arena l).mono (seedGrid_dvd u)))
  have d₂ := c.dist_twitch hm l (a ∘ q)
  have d₃ : dist (m.act g Y) (m.act g (c.photo m l)) ≤ 4 * seedErr u := by
    rw [Meter.act,dist_gateAct,dist_comm]
    exact hy
  show dist (m.act g (cadd Y Z)) (cadd Y Z) ≤ _
  rw [show m.act g (cadd Y Z) = cadd (m.act g Y) (m.act g Z) from gateAct_cadd .., e]
  let F := c.focus m (fun _ => center D.arena l)
  have left : dist (cadd (m.act g Y) Z) (cadd F Z) ≤
      4 * seedErr u + (seedErr u + seedErr u) := by
    dsimp only [F,Z]
    rw [c.cadd_twitch hm l q hq a]
    exact (d ..).trans ((dist_triangle ..).trans (add_le_add d₃ d₂))
  have right : dist (cadd F Z) (cadd Y Z) ≤ seedErr u + 4 * seedErr u :=
    (d ..).trans ((dist_triangle ..).trans (add_le_add ((dist_comm ..).trans_le d₁) hy))
  exact (dist_triangle ..).trans ((add_le_add left right).trans (by money only))

end Canvas
end OAI.NumberTheory.ShaFiniteness.Arch
