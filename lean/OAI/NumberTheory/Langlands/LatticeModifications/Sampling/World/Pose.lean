module

public import OAI.NumberTheory.Langlands.LatticeModifications.Wall.ButtonPairAPI.ButtonPair
import OAI.NumberTheory.Langlands.LatticeModifications.Wall.WideDisk
import OAI.NumberTheory.Langlands.LatticeModifications.Tags.WittBox
import OAI.NumberTheory.Langlands.LatticeModifications.LiftBox

/-! # Perturbing a button through a specified site -/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World
open Wall Shape Scene Tune

variable {R : Roster} {S : Shape R} {F : FieldOver R.toGround} {C : Scene S F}
variable {x y : C.Framed}

abbrev Close (s : ℝ) (x y : C.Framed) := Tune.Near (.const s) (ofFramed x) (ofFramed y)

abbrev DataNear (s : ℝ) := Matrices.Near (S := S) F.osc (.const s)

lemma mul_right {s} {x y : S.Matrices F.osc.W} (h : DataNear s x y) (z) :
    DataNear s (x*z) (y*z) :=
  fun i => ⟨fun j => ((h i).before j).mul (.refl ..), (h i).last.mul (.refl ..)⟩

lemma close_sharpen {s t} (hs : 0 < s) (le : s ≤ t) (h : Close s x y)
    (d : DataNear t (ofFramed x).data (ofFramed y).data) : Close t x y := by
  obtain ⟨m,e⟩ := Tune.move_spec (.const (hs.trans_le le)) d
  have eq := ((m.mono (Depths.const_mono le)).symm.trans h).ext (.const hs) e
  rw [eq] at m; exact m

lemma close_lift {s} (hs : 0 < s) {z} (h : C.Near (.const s) x.strings z) :
    ∃ y, Close s x y ∧ y.strings = z := by
  have ok (i) : (C.tags i).BoxOK F.depth R.p := Tags.ofTag_boxOK ..
  have nat := Depths.Native.const (S := S) hs
  choose f hf ef using fun i => Tags.Framed.exists_perturb (ok i) (nat i) (x i) (z i) (h i)
  exact ⟨fun i => (x i).perturb _ (f i),
    near_iff.mpr (fun i => (x i).perturb_box (ok i).toDepthOK (nat i) (hf i)),
    funext ef⟩

open Filter Topology in
public lemma btn_small {z : S.Rung → F.osc.ball} (hz : ∀ i, ‖z i‖ < 1)
    {s : ℝ} (hs : 0 < s) :
    ∃ t > 0, t ≤ s ∧ Depths.Button (.const t) z := by
  have h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Depths.Button (.const t) z :=
    eventually_all.mpr fun i => mem_nhdsWithin_of_mem_nhds
      ((continuous_neg.rexp.tendsto 0) (le_mem_nhds (by simpa using hz i)))
  obtain ⟨t,⟨ht,le⟩,k⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsGT hs)).and h).exists
  exact ⟨t,ht,le.le,k⟩

lemma close_button {s} (hs : 0 < s) (h : Close s x y) {z} (hz : ∀ i, ‖z i‖ < 1) :
    Close s (x.button z) (y.button z) := by
  obtain ⟨t,ht,le,k⟩ := btn_small hz hs
  apply close_sharpen ht le
  · exact ((ofFramed x).button_near (.const ht) k).symm.trans
      ((h.mono (Depths.const_mono le)).trans ((ofFramed y).button_near (.const ht) k))
  · change DataNear _ ((ofFramed _).button _).data ((ofFramed _).button _).data
    rw [button_data _ (.const ht) k,button_data _ (.const ht) k]
    exact mul_right h.data _

lemma close_undo {s} (hs : 0 < s) {z} (hz : ∀ i, ‖z i‖ < 1) (h : Close s (x.button z) y) :
    ∃ w, Close s x w ∧ w.button z = y := by
  obtain ⟨t,ht,_,k⟩ := btn_small hz hs
  have d := mul_right h.data (rise z)⁻¹
  change DataNear _ (((ofFramed x).button z).data * _) _ at d
  rw [button_data _ (.const ht) k,mul_inv_cancel_right] at d
  obtain ⟨m,e⟩ := move_spec (.const hs) d
  let w := (ofFramed x).move ((ofFramed y).data * (rise z)⁻¹)
  refine ⟨w.toFramed,m,?_⟩
  have step : Close s x w.toFramed := m
  exact ((close_button hs step hz).symm.trans h).ext (.const hs) (by
    exact ((w.button_data (.const ht) k).trans
      (congrArg (· * rise z) e)).trans (inv_mul_cancel_right ..))

@[expose] public def boothDial (x : C.Framed) : Display C Empty C.Strings where
  frame z := x.button (z ∘ Sum.inl)
  vec _ := 0
  site z := (x.button (z ∘ Sum.inl)).strings

lemma booth_harm (x : C.Framed) : (plain C).Harmonious 0 (boothDial x) where
  has _ := rfl
  lift z hz _ := by
    obtain ⟨a,h⟩ := (FlatArc.const x).button (z ∘ Sum.inl) (fun i => hz _)
    simp only [FlatArc.eval_const] at h
    exact ⟨trivial,a,0,fun i => i.elim,fun v => ⟨h v,Subsingleton.elim ..⟩⟩

public lemma booth_polar (bt : ButtonAPI) (pair : ButtonPairAPI)
    (x : C.Framed) : (plain C).Polar 0 0 x (boothDial x) where
  frame _ := rfl
  vec _ i := i.elim
  has _ := rfl
  foot _ ht h := by
    simp only [boothDial, Function.comp_def, Pi.zero_apply]
    rw [show x.button (fun _ => 0) = x from x.button_zero]
    exact x.button_near (.const ht) (fun i => h _)
  check hw _ _ _ := ⟨hw,fun i => i.elim⟩
  test := pair.single x (Equiv.sumEmpty _ _).symm
  cover h t := by
    obtain ⟨s,hs,hs'⟩ := h.1
    obtain ⟨z,hz,k⟩ := bt.dense x (.const hs) hs' t
    refine ⟨Sum.elim z (fun i => i.elim), ?_, k.symm⟩
    rintro (i|i)
    · exact (hz i).trans_lt (Real.exp_lt_one_iff.mpr (neg_neg_of_pos hs))
    · exact i.elim
  pose {z t y} hz ht h := by
    obtain ⟨a,ha,rfl⟩ := close_lift (x := x.button (z ∘ Sum.inl)) ht h
    obtain ⟨w,hw,rfl⟩ := close_undo ht (fun i => hz.1 _) ha
    refine ⟨boothDial w,⟨booth_harm _,fun hu => ?_,fun hu => ?_,fun _ i => i.elim⟩, rfl⟩
    · exact (close_button ht hw (fun i => hu.1 _)).strings (.const ht)
    · exact (close_button ht hw (fun i => hu.1 _)).mono (Depths.const_mono (by linarith))

public lemma plain_polars (bt : ButtonAPI) (pair : ButtonPairAPI)
    (C : Scene S F) : (plain C).WithPolars :=
  ⟨0,fun i => i.elim,0,fun x => ⟨_,booth_polar bt pair x⟩⟩

end OAI.NumberTheory.Langlands.LatticeModifications.Sampling.World
