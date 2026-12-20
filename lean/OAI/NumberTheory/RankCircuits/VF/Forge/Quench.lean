/- Changed for OAI.NumberTheory.EllipticRank (sparse). -/
module
public import OAI.NumberTheory.RankCircuits.VF.Forge.Spun
public import OAI.NumberTheory.RankCircuits.VF.Forge.Fired
public import OAI.NumberTheory.RankCircuits.VF.Forge.Crossing
public import OAI.NumberTheory.RankCircuits.VF.Forge.Extract
public import OAI.NumberTheory.RankCircuits.Weave.Equivariant

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.RankCircuits.VF.Forge

open NSA Growth ScaleSeq Square HX HX.Obj Igneous

set_option synthInstance.maxSize 4096


variable {z : Archive} {s : Slot}
variable [PlaceAPI]

variable {p : Pair} {X : Wind z} {Y : Flurries z p}
variable {Z : Core z} {R : Wind z} {T : Flurries z p}

namespace Spin
variable (a : Spin z)

omit [PlaceAPI] in
theorem weave_hazy (hs : s.Good pin) {U V : Snow z s} (h : U.Hazy gust V) :
    (z.main.weave s U).Hazy gust (z.main.weave s V) := by
  have w : z.main.WeftOK s := by xtrop
  xrtrop only [h,w.nd_sq U V,hs]

omit [PlaceAPI] in
theorem card (hs : s.Good pin) {U V : Snow z s} (u : U.box amplitude) (v : V.box amplitude)
    (h : V.Hazy gust ((a.onSlot s).move V)) {α} (m : gust.Mod α) :
    α * s.nu * ((z.main.weave s ((a.onSlot s).move U)).nd (z.main.weave s V)).val ^ 2 / 2
     =ₐ[gust.v]
    α * s.nu * ((z.main.weave s U).nd (z.main.weave s V)).val ^ 2 / 2 := by
  have live : z.main.Live s := by xtrop only [hs]
  have e := (Flag.Hazy.refl _).ndsq (weave_hazy hs h)
    ((Flag.box.fits (u.move (a.onSlot s)) gust_cap).map (z.main.weaver s))
    ((v.fits gust_cap).map (z.main.weaver s)) (gust_G z)
  change ((z.main.weave s ((a.onSlot s).move U)).nd _) ^ 2 =ₐ[_]
    ((z.main.weave s ((a.onSlot s).move U)).nd _) ^ 2 at e
  rw [Station.equiv_weave_nd live _ (a.rad live)] at e
  have t : gust.Mod s.nu := by xtrop only [hs]
  xrtrop -triggers only [m,t,e,edge_v (gust_G z)]

abbrev spinCore := a.onSlot z.vf.B

theorem height {Z : Core z} (b : Z.box amplitude) :
    (z.vf.height (a.spinCore.move Z)).val =ₐ[gust.v] (z.vf.height Z).val := by
  have h := z.vf.height_ver (by xtrop only [a.price]) (a.hom z.vf.live_B)
    (b.fits (by xtrop only []))
  xrtrop only [h]

variable [SQ.Soundness]

theorem portrait (hs : s.Good pin) {Z : Core z} {V}
    (p : z.vf.Portrait s Z V) :
    z.vf.Portrait s (a.spinCore.move Z) ((a.onSlot s).move V) :=
  (z.vf.portrait_ver_iff (fine z hs) (by xtrop only [a.price])
    (a.hom z.vf.live_B) (a.hom (by xtrop)) ..).mpr p

open SQ.Setup.Trio

theorem objective_move (r : Run p X Y Z R T) :
    (trio z p).objective X Y (a.spinCore.move Z)
        ((a.onSlot hiSlot).move R) (fun i => (a.onSlot (p.L i)).move (T i))
      =ₐ[gust.v] (trio z p).objective X Y Z R T := by
  have h := a.card (s:=hiSlot) (α:=αH) (by xtrop) r.response.boxH r.sleet.box
    (a.high r.sleet) (by xtrop)
  have l i := a.card (s:=p.L i) (α:=αL (p.L i)) (by xtrop only [p.low i])
    (r.response.boxL i) (r.frost i).box (a.low (r.frost i) r.sleet) (by xtrop only [p.low i])
  rw [objective, objective,Iso.nnorm_move]
  unfold both
  exact (((a.height r.response.box).add (by xtrop -triggers only [])).add h).add ((l false).add (l true))

theorem team (r : Run p X Y Z R T) :
    (trio z p).Team (a.spinCore.move Z)
      ((a.onSlot hiSlot).move R) (fun i => (a.onSlot (p.L i)).move (T i)) where
  box := r.response.box.move _
  boxH := r.response.boxH.move _
  boxL i := (r.response.boxL i).move _
  portraitH := a.portrait (s:=hiSlot) (by xtrop) r.response.portraitH
  portraitL i := a.portrait (s:=p.L i) (by xtrop only [p.low i]) (r.response.portraitL i)

theorem crossing_mass (r : Run p X Y Z R T) :
    gust.Tiny ((a.spinCore.move Z).nowe Z (-z.main.G.res lag)).val := by
  have e := r.response.optimal _ _ _ (a.team r) (z.main.G.res lag) (by xrtrop) (by xrtrop)
  have m : 0 < (trio z p).κ * (z.main.G.res lag).val ∧
      gust.Mod ((trio z p).κ * (z.main.G.res lag).val)⁻¹ := by simp only; xrtrop
  xrtrop -triggers only [m,e,a.objective_move r,gust_g z,
    (a.spinCore.move Z).nowe_nonneg Z (-z.main.G.res lag)]

variable [SQ.Tight]

theorem rounded_fixed (h : Fired X Z) (t) :
    pin.Tiny ((((a.spinCore.move Z).cut t).leak (Z.cut t)) / z.vf.space.volumeUnit).val := by
  obtain ⟨_,_,_,_,_,r,_,k,rfl⟩ := h
  rw [Iso.move,CutMap.map_round]
  exact crossing (r.response.box.move _) (a.crossing_mass r) (r.round_jump k) t

/-- Each loose cut of a fired core is stable under spins through pin. -/
theorem fixed (h : Fired X Z) (hs : s.Good pin) (t) :
    (z.main.ver s a.A).image (((extract Z).Y s).cut t) ⊆ₐ[pin] ((extract Z).Y s).cut t := by
  rw [← a.hom (by xtrop), ← Iso.cut_move, Sub.leAt_eye]
  have u := h.kindled.portrait hs
  have d := ((a.portrait hs u).cut t).leak (fine z hs) (u.cut t)
  have k := a.rounded_fixed h t
  rw [z.vf.unit_space] at k
  have l : 0 < z.vf.len ∧ z.main.G.Mod z.vf.len ∧ z.main.G.Mod z.vf.len⁻¹ := by xtrop only []
  have m : pin.Mod s.mu := by xtrop only [hs]
  xrtrop -triggers only [d,k,l,m,s.mu_pos,pin_G z,pin_f z,Scale.res_approx l.2.1,
    (((a.onSlot s).move ((extract Z).Y s)).cut t).leak_nonneg (((extract Z).Y s).cut t)]

end Spin

end OAI.NumberTheory.RankCircuits.VF.Forge
