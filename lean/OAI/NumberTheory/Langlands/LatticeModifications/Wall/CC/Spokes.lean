module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC.Sails
public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonPairAPI.ButtonPair

/-!
# Polar display
-/

public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC

open AlgebraicGeometry.Langlands

open Shape Scene

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround}

open Sampling Duo

variable {f : Fan S} {e : Season f F} {T : Trait S} {N : Precision S}

open World Filter Topology

variable (x : e.C.Framed)

private lemma showed {z : Knob S F} (hz : ValidDial (tick e) z) :
    (scene e x z).site = (sails e x).site z :=
  scene_site x (fun r => (hz.2 r).le)

private def variant (j : Twist S F) : Display e.C S.Rung e.Pair where
  frame z := (j.go (scene e x z)).x
  vec z := (j.go (scene e x z)).vec
  site z := (j.go (scene e x z)).site

variable (h : e.Active T N)
include h

private lemma harmony (j : Twist S F) :
    (stage e).Harmonious (tick e) (variant x j) where
  has _ := Cradle.has _
  lift := by
    intro A _ _ _ _ _ _ z hz hv
    obtain ⟨w,hw,rw⟩ := ratio_flat h (fun r => (hv r).le)
    obtain ⟨a,ha⟩ := center x hz
    have g : Float (fun p => scene e x (z.atPt p)) := by
      simpa only [scene,ha,hw] using float_fanout h a w
    have g' := g.twist h j
    obtain ⟨b,hb⟩ := g'.front
    let c := zeroeth j.change
    let s (i) := (c i : F.K)
    let v : F.FlatVec S.Rung A := fun i => w i + (show unitBall (Ban F.K A) from (F.perf A).incl.ball (c i))
    refine ⟨g'.allows,b,v,fun i => ⟨s i,?_⟩,fun p => ⟨(hb p).symm, ?_⟩⟩
    · rw [show (v i : Ban F.K A) = _ + algebraMap _ _ (s i) from rfl,
        add_sub_cancel_right]
      exact rw i (hv i)
    · change _ = (j.go _).vec
      rw [Twist.vec,scene_vec,hw]
      funext i
      apply Subtype.ext
      change Ban.eval p (_ + algebraMap _ _ (s i)) = Ban.eval p _ + s i
      rw [map_add,AlgHom.commutes]
      rfl

private lemma sways (hc : BoxReady e.C) {t} (ht : 0 < t)
    (gt : gate e ≤ .const (t/2)) {z} (hz : ValidDial (tick e) z)
    {y} (hy : y ∈ e.C.duo.ball ((sails e x).site z) t) :
    ∃ p, (stage e).Poses (tick e) (sails e x) t p ∧ p.site z = y := by
  rw [← showed x hz] at hy
  have le := Depths.const_mono (S:=S) (show t/2 ≤ t by linarith)
  obtain ⟨j,g,gy⟩ := exists_twist h hc ht (gt.trans le) _ hy
  refine ⟨variant x j,⟨harmony x h j,?_,?_,?_⟩,gy⟩
  · intro z hz
    rw [← showed x hz]
    exact g.both _ h ht
  · intro z _
    exact (g.near (scene e x z) ht).mono le
  · intro z _
    have k := g.vec (scene e x z) h gt
    rw [scene_vec] at k
    exact k

private lemma wide_cover (button : ButtonAPI) {y} (g : (stage e).Base x y) (t : ℝ) :
    ∃ z, Wide z ∧ (stage e).near t ((sails e x).site z) y := by
  obtain ⟨⟨s,hs,hx⟩,_,_,⟨a,rfl,rfl,rfl⟩,-⟩ := g
  obtain ⟨z,hz,hv,hy⟩ := sails_dense x button h hs (a.here h) hx t
  refine ⟨z,?_,hy⟩
  rintro (r|r)
  · exact (hz r).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
  · refine (hv r).trans_lt ?_
    rw [norm_tick h, Real.exp_lt_one_iff, neg_lt_zero]
    exact (gate_native h _).pos _

private lemma test_dial (button : ButtonAPI) {z : Knob S F} (hz : Wide z)
    {y} (g : (stage e).Base x y)
    {t} (ht : f.depths e.finish ≤ .const t)
    (hy : y ∈ e.C.duo.ball ((sails e x).site z) t) : ValidDial (tick e) z := by
  obtain ⟨-,_,_,⟨a,rfl,rfl,rfl⟩,hv⟩ := g
  have ev : ∀ᶠ s in 𝓝[>] (0:ℝ), (f.depths s).Button a.vec := by
    refine eventually_all.mpr fun r => mem_nhdsWithin_of_mem_nhds ?_
    simp_rw [rung_time]
    exact (show Continuous (fun s => Real.exp (-((weight f r : ℝ) * (s/f.W)))) by
      fun_prop).tendsto 0 (le_mem_nhds (by simpa using hv r))
  obtain ⟨s,v,s0,s1⟩ := (ev.and (Ioo_mem_nhdsGT h.radius_pos)).exists
  have link := (sat_link h a.x a.q s0.le s1.le).mpr v
  have st := (f.depths_mono
    (show e.start + s ≤ e.finish from add_le_add le_rfl s1.le)).trans ht
  have nx : e.C.Near _ _ _ := duo_ball.mp hy false
  have ny : e.C.Near _ _ _ := duo_ball.mp hy true
  have n : e.C.Near (f.depths (e.start + s)) (foreground e x z).strings
      (background e x z).strings :=
    (nx.mono st).trans (Near.trans link (ny.symm.mono st))
  have ev' : ∀ᶠ d in 𝓝[>] (0:ℝ), (Depths.const d).Button (z ∘ Sum.inr) :=
    eventually_all.mpr fun r => mem_nhdsWithin_of_mem_nhds
      (continuous_neg.rexp.tendsto 0 (le_mem_nhds (by simpa using hz (.inr r))))
  obtain ⟨d,b,(d0 : 0 < d)⟩ := (ev'.and self_mem_nhdsWithin).exists
  have v := button.recover (foreground e x z) (.const d0) b
    (f.depths_native (add_pos h.start_pos s0)) n
  refine ⟨hz,fun r => (v r).trans_lt ?_⟩
  rw [norm_tick h, gate, Real.exp_lt_exp, neg_lt_neg_iff,rung_time,rung_time]
  exact mul_lt_mul_of_pos_left
    ((div_lt_div_iff_of_pos_right f.W_pos).mpr (lt_add_of_pos_right _ s0))
    (Nat.cast_pos.mpr (weight_pos _))

omit h in
private lemma foot {t : ℝ} (ht : 0 < t)
    {z : Knob S F} (hz : ∀ i, ‖z i‖ ≤ Real.exp (-t)) :
    (stage e).near t ((sails e x).site 0) ((sails e x).site z) := by
  have c : foreground e x 0 = x := x.button_zero
  have b : background e x 0 = x := (Framed.button_zero _).trans c
  apply (duo_twice _ _ _ _ _).mpr
  change e.C.Near _ (foreground e x 0).strings _ ∧ e.C.Near _ (background e x 0).strings _
  rw [c,b]
  have nc : e.C.Near (.const t) x.strings (foreground e x z).strings :=
    x.button_near (.const ht) (fun r => hz (.inl r))
  exact ⟨nc,nc.trans ((foreground e x z).button_near (.const ht) (fun r => hz (.inr r)))⟩

lemma stage_polars (hc : BoxReady e.C) (button : ButtonAPI) (pair : ButtonPairAPI) :
    (stage e).WithPolars := by
  obtain ⟨L,hl,hL⟩ := ((large_enough (f.depths e.finish)).and (eventually_gt_atTop 0)).exists
  refine ⟨tick e,tick_ne h,L+L,fun x => ⟨sails e x,{
    frame := fun _ => rfl
    vec := fun hz => ratio_ok (fun r => (hz.2 r).le)
    has := fun {z} hz => ⟨scene e x z,rfl,(scene_vec x z).symm,(showed x hz).symm⟩
    foot := fun _ ht n => foot x ht n
    cover := wide_cover x h button
    check := fun w g t => test_dial x h button w g (hl.trans (Depths.const_mono (by linarith)))
    pose := fun w t => sways x h hc (by linarith)
      (((f.depths_mono (show e.start ≤ e.finish from le_add_of_nonneg_right h.radius_pos.le)).trans
        hl).trans (Depths.const_mono (by linarith))) w
    test := ?_
  }⟩⟩
  intro a ha α hα d
  obtain ⟨s,m,g⟩ := pair.double x (Equiv.refl _) ha α hα d
  exact ⟨s,m,fun t ht z w =>
    (duo_twice (foreground e x _).strings (foreground e x _).strings
      (background e x _).strings (background e x _).strings t).trans (g t ht z w)⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Wall.CC
