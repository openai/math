module

public import OAI.NumberTheory.Langlands.LatticeModifications.ClassicalPilot
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.Depths
public import OAI.NumberTheory.Langlands.LatticeModifications.DataBox

import OAI.NumberTheory.Langlands.LatticeModifications.Tags.Pixel

/-! # Pixel in a classical scene -/

public section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Framed

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}

private lemma eqi (inj : Function.Injective (pilot (C := C)))
    (x : C.Framed) (i : R.I) (u : (C.tags i).Framed)
    (he : u.data = (x i).data)
    (hg : Gauge.map F.residueFrame u.close = Gauge.map F.residueFrame (x i).close) :
    u = x i := by
  classical
  let w : C.Framed := Function.update x i u
  have hw : w i = u := Function.update_self ..
  have ho (j) (h : j ≠ i) : w j = x j := Function.update_of_ne h ..
  suffices w = x from hw.symm.trans (congrFun this i)
  have e : w.pilot.data = x.pilot.data := by
    apply S.full_bijective.1
    rw [pilot_full,pilot_full]
    funext j
    change (w j).data = (x j).data
    by_cases h : j = i
    · rw [h,hw,he]
    · rw [ho j h]
  apply inj
  refine Pilot.ext e (Badge.ext ?_ (funext fun j => ?_))
  · rw [← Pilot.red, ← Pilot.red, e]
  rw [pilot_g,pilot_g]
  by_cases h : j = i
  · rw [h,hw,hg]
  · rw [ho j h]

private lemma eq_of_shift (inj : Function.Injective (pilot (C := C)))
    {x y : C.Framed} (hb : x.pilot.badge = y.pilot.badge) (i : R.I)
    {d : (S.profile i).BoxIdx → ℝ} (hd : Profile.Native (R.p : ℝ) d)
    {v : (S.profile i).SliceIdx → WittVector R.p (unitBall F.K)}
    (hv : ∀ c, v c ∈ Ideal.comap
      (algebraMap (WittVector R.p (unitBall F.K)) (Witt.Frame R.p F.K))
      (F.depth (d ((S.profile i).outIdx c.1))))
    (he : (x i).data = (y i).data.shift v) :
    x i = (y i).perturb F.depth v ∧ Tags.Framed.Box F.depth d (x i) (y i) := by
  have h : (C.tags i).DepthOK F.depth R.p := Tags.witt_depthOK ..
  have b := (y i).perturb_box h hd hv
  have eq : (y i).perturb F.depth v = x i := by
    refine eqi inj x i _ (((y i).perturb_data h hd hv).trans he.symm) ?_
    rw [← pilot_g,hb,pilot_g]
    obtain ⟨t,ht,ht'⟩ := b.near hd
    simp only [FieldOver.residueFrame,Gauge.map_comp_apply]
    exact congrArg _ (ht'.symm.red ht)
  rw [eq] at b
  exact ⟨eq.symm, ⟨fun i => (b.data.before i).symm,b.data.last.symm⟩,b.close.symm⟩

lemma pixel_box (inj : Function.Injective (pilot (C := C))) {d : S.Depths} (hd : d.Native)
    {x y : C.Framed} (hb : x.pilot.badge = y.pilot.badge) (i : R.I)
    {v : (S.profile i).SliceIdx → WittVector R.p (unitBall F.K)}
    (hv : ∀ c, v c ∈ Tags.integralDepth R.p F.K (d i ((S.profile i).outIdx c.1)))
    (he : (x i).data = (y i).data.shift v) :
    x i = (y i).perturb F.depth v ∧ Tags.Framed.Box F.depth (d i) (x i) (y i) := by
  refine eq_of_shift inj hb i (hd i) ?_ he
  simpa only [FieldOver.depth,Tags.comap_depth]

lemma pixel (inj : Function.Injective (pilot (C := C))) {d : S.Depths} (hd : d.Native)
    {x y : C.Framed} (hb : x.pilot.badge = y.pilot.badge) (i : R.I)
    {z : (S.profile i).SliceIdx → unitBall F.K} (hz : ∀ j, ‖z j‖ < 1)
    (he : (x i).data = (y i).data.shift (fun j => WittVector.teichmuller R.p (z j))) :
    Tags.String.Box F.depth (d i) (x.strings i) (y.strings i) ↔
      ∀ c, z c ≠ 0 → d i ((S.profile i).outIdx c.1) ≤ -Real.log ‖z c‖ := by
  let v := fun j => WittVector.teichmuller R.p (z j)
  have h : (C.tags i).DepthOK F.depth R.p := Tags.witt_depthOK ..
  have eq : x i = (y i).perturb F.depth v := by
    obtain ⟨s,hs,hs'⟩ := Tags.exists_depth_teich (p := R.p) hz
    have hn : Profile.Native (R.p : ℝ) (fun _ : (S.profile i).BoxIdx => s) :=
      .const h.one_lt.le hs
    exact (eq_of_shift inj hb i hn hs' he).1
  have hsym : Tags.String.Box F.depth (d i) (x.strings i) (y.strings i) ↔
      Tags.String.Box F.depth (d i) (y i).string (x i).string :=
    ⟨fun a => a.symm, fun a => a.symm⟩
  rw [hsym,eq]
  refine (Tags.pixel (y i) (hd i) hz).trans (forall_congr' fun j => ?_)
  by_cases hzj : z j = 0
  · simp [hzj, (Real.exp_pos _).le]
  rw [imp_iff_right hzj, ← Real.log_le_iff_le_exp (norm_pos_iff.mpr hzj)]
  rw [← neg_le_neg_iff, neg_neg]

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.Scene.Framed
