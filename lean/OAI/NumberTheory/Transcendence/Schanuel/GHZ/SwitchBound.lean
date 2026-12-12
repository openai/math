module

public import OAI.NumberTheory.Transcendence.Schanuel.GHZ.Switches
public import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit

/-!
# Finite thermal estimate for a switch

At finite hub use thermal addition. For signed tiles,
the hub excess fee above normalized volume is bounded explicitly.
Passing to limits gives a sharp enough exponential tail.
We also treat scalar tiles.
-/

@[expose] public section
noncomputable section

open OAI.Analysis

namespace OAI.NumberTheory.Transcendence.Schanuel

namespace GHZ

open Presentation Circuit Filter Topology

open Tensor Tensor.Flat ThermalPrice Matrix

section
open Classical

def softness (b : VolumeData) (d : PortLayout) (h : ℝ) :=
  width (insert (b.hub h) (d.sites.image wall)) + b.t

lemma softness_pos (b : VolumeData) (d : PortLayout) (h : ℝ) : 0 < softness b d h :=
  add_pos_of_nonneg_of_pos (width_insert_wall_nonneg d.sites_nonempty _) b.tpos

lemma softness_le (b : VolumeData) (d : PortLayout) (h : ℝ) :
    softness b d h ≤ |h| + 2 * d.rad + b.t :=
  add_le_add_left (b.side.width_hub_le h d.sites_nonempty (fun _ => d.le_rad)) _

lemma le_softness (b : VolumeData) (d : PortLayout) (h : ℝ) : h ≤ softness b d h := by
  rw [softness, width_insert_wall d.sites_nonempty]
  have he (a : ℝ) : h ≤ dist (b.hub h) (wall a) := by
    rw [VolumeData.hub, Side.dist_hub_wall]
    exact Real.le_sqrt_of_sq_le (le_add_of_nonneg_right (sq_nonneg _))
  linarith [he (d.sites.min' d.sites_nonempty), he (d.sites.max' d.sites_nonempty),
    width_wall_nonneg (s := d.sites), b.tpos]

variable {X : Type} [Fintype X] [Nonempty X] (b : VolumeData) (h : ℝ)

lemma fee_player (p : Tile X) : (p.player b.t).fee b h = p.gen.fee b h + p.pay := by
  rw [Gen.fee_eq, Gen.fee_eq]
  have he : ThermalPrice.vec (p.player b.t).mat = p.factor b.t • ThermalPrice.vec p.gen.mat := rfl
  rw [he, Thermal.log_smul _ _ (p.factor_ne _) p.gen.vec_ne, Tile.factor,
    Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le,
    Real.log_exp, mul_div_cancel₀ _ b.tpos.ne']
  rw [add_comm p.pay, add_sub_right_comm]; rfl

lemma kernel_face {p : Gen X} {d : PortLayout} {A} (hc : Cost b.t d p.portLayout A 0) :
    b.price.ρ (d.scene (b.hub h) X) (ThermalPrice.vec (p.mat * A)) ≤ p.face b h := by
  rw [Gen.face_eq]
  simpa using! b.price.kernel_right hc.tp hc.op (Layout.atom (b.hub h) X) p.mat

lemma fee_add (g p q : Gen X) {A B}
    (ha : Cost b.t g.portLayout p.portLayout A 0)
    (hb : Cost b.t g.portLayout q.portLayout B 0)
    (e : g.mat = p.mat * A + q.mat * B) :
    let w := softness b g.portLayout h
    Real.exp (g.fee b h / w) ≤ Real.exp (p.fee b h / w) + Real.exp (q.fee b h / w) := by
  intro w
  have hw : 0 < w := softness_pos ..
  have eq (g : Gen X) : Real.exp (g.fee b h / w) *
      Real.exp ((h + b.t / 2) * Real.log (Fintype.card X) / w) =
      g.face b h ^ w⁻¹ := by
    rw [← Real.exp_add, ← add_div, ← Gen.fee_mass _ _ _ hw,
      SumAsymptotics.mass_eq (by positivity) hw]
  refine le_of_mul_le_mul_right ?_ (Real.exp_pos ((h + b.t / 2) * Real.log (Fintype.card X) / w))
  rw [eq, add_mul (Real.exp _), eq, eq, Gen.face_eq, e]
  refine (b.price.add _ (Finset.insert_nonempty ..) (g.portLayout.scene_supp _ _)
    (ThermalPrice.vec (p.mat * A)) (ThermalPrice.vec (q.mat * B))).trans ?_
  exact add_le_add (Real.rpow_le_rpow (b.price.nonneg ..) (kernel_face b h ha) (by positivity))
    (Real.rpow_le_rpow (b.price.nonneg ..) (kernel_face b h hb) (by positivity))

lemma heat_exp (p q : Tile X) (d : Bin p.gen.portLayout q.gen.portLayout) (r : ℝ) :
    let w := softness b d.dst h
    Real.exp (d.heat p q r b / w) ≤
      Real.exp ((p.gen.fee b h + p.pay) / w) +
      Real.exp ((q.gen.fee b h + q.pay - r) / w) := by
  intro w
  rw [Bin.heat]
  refine le_trans ((Real.exp_le_exp.mpr <| div_le_div_of_nonneg_right
    (Gen.vol_le _ b h) (softness_pos ..).le).trans
    (fee_add b h _ (p.player b.t) ((q.shift (-r)).player b.t)
       (d.cost_inL b.t) (d.cost_inR b.t) (d.thaw_mat p q r b.t))) ?_
  rw [fee_player, fee_player, sub_eq_add_neg, add_assoc _ q.pay]
  exact le_rfl

end

lemma soft_le {x y w : ℝ} (hw : 0 < w)
    (h : Real.exp (x / w) ≤ 1 + Real.exp (y / w)) :
    x ≤ w * Real.exp (y / w) :=
  (div_le_iff₀' hw).mp (by linarith [Real.add_one_le_exp (x / w)])

lemma soft_max {x y w : ℝ} (hw : 0 < w)
    (h : Real.exp (x / w) ≤ 1 + Real.exp (y / w)) :
    x ≤ max 0 y + w := by
  rw [← div_le_div_iff_of_pos_right hw, ← Real.exp_le_exp, add_div, div_self hw.ne',
    Real.exp_add]
  have hy := Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (le_max_right (0:ℝ) y) hw.le)
  have hu : 1 ≤ Real.exp (max 0 y / w) := Real.one_le_exp_iff.mpr (by positivity)
  nlinarith [Real.add_one_le_exp 1]

lemma fee_scalar (g : Gen Unit) (b : VolumeData) (h : ℝ) : g.fee b h = g.vol b := by
  apply le_antisymm _ (Gen.vol_le ..)
  apply le_ciInf
  intro k
  have l := (abs_le.mp (b.price.log_hub (b.hub h) (b.hub k) g.portLayout.bank g.vec_ne)).2
  rw [Gen.fee_eq, Gen.fee_eq]
  simp only [Fintype.card_unit, Nat.cast_one, Real.log_one, mul_zero, sub_zero] at *
  exact sub_nonpos.mp l

lemma sqrt_sub_le {h : ℝ} (hh : 0 < h) (a : ℝ) :
    Real.sqrt (h^2 + a^2) - h ≤ a^2 / (2*h) := by
  rw [le_div_iff₀ (by positivity)]
  linarith [sq_nonneg (Real.sqrt (h^2 + a^2) - h),
    Real.sq_sqrt (by positivity : 0 ≤ h^2 + a^2)]

lemma signed_tail {X : Type} [Fintype X] [Nonempty X] (c : Config X)
    (a b e : ℝ) (k : VolumeData) (r : ℝ) {h : ℝ} (hh : 0 < h) :
    let p := Tile.signed c (0*e) (0*e)
    let q := Tile.signed c (a*e) (b*e)
    ∀ d : Bin p.gen.portLayout q.gen.portLayout,
    let w := softness k d.dst h
    d.heat p q r k ≤ w * Real.exp ((e^2 * Real.log (Fintype.card X) / 2 *
      (a^2 + b^2) / (2*h) - r) / w) := by
  intro p q d w
  have hw : 0 < w := softness_pos ..
  apply soft_le hw
  refine (heat_exp k h p q d r).trans (add_le_add ?_ ?_)
  · have l := Tile.fee_signed c (0*e) (0*e) k h
    rw [l]
    rw [VolumeData.hub, Side.dist_hub_wall]
    simp [Real.sqrt_sq hh.le]
  · apply Real.exp_le_exp.mpr
    apply div_le_div_of_nonneg_right _ hw.le
    apply sub_le_sub_right
    rw [Tile.fee_signed, VolumeData.hub, Side.dist_hub_wall, Side.dist_hub_wall]
    have he : (Real.sqrt (h^2 + (a*e)^2) + Real.sqrt (h^2 + (b*e)^2)) / 2 - h ≤
        ((a*e)^2/(2*h) + (b*e)^2/(2*h))/2 := by
      linarith [sqrt_sub_le hh (a*e), sqrt_sub_le hh (b*e)]
    apply (mul_le_mul_of_nonneg_right he (Real.log_nonneg (by exact_mod_cast Fintype.card_pos))).trans
    exact le_of_eq (by ring)

open ShiftedLattice

variable {ι : Type} {s : Season ι} {X : ThermalReg s.thermalScale}

lemma Board.tends_softness {p q : Series s X} (d : Board p q) (m : Model s)
    {h : ℝ} (hh : 0 ≤ h) :
    Tendsto (fun j => softness (m.W.bell j) (d.bin (m.ix j)).dst h) m.W.U (𝓝 h) := by
  have hr := (m.mild_div d.rad).tendsto (fun j =>
    div_nonneg (PortLayout.rad_nonneg _) (m.W.eps_pos j).le)
  simp only [mul_div_cancel₀ _ (m.W.eps_pos _).ne'] at hr
  have hu := ((hr.const_mul 2).const_add |h|).add m.W.t_zero
  rw [mul_zero, add_zero, add_zero] at hu
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (show Tendsto _ _ (𝓝 h) by simpa only [abs_of_nonneg hh] using hu)
    (fun _ => le_softness ..) (fun j => by
      simpa only [abs_of_nonneg hh] using! softness_le (m.W.bell j) (d.bin _).dst h)

lemma eq_of_call_zero {A : Type*} {H : Type*} [Lattice A] [AddCommGroup H] [LinearOrder H]
    [IsOrderedAddMonoid H] [Ledger A H] {x y : A} (hv : vol x = vol y) (h : call x y 0 ≤ 0) :
    y = x := by
  rw [call, shift_zero] at h
  exact eq_of_le_of_vol (gap_eq_zero.mp (h.antisymm (gap_nonneg ..))) hv.le

variable [Sound] (m : Model s)

lemma Series.lat_scalar (q : Series s unitR) (h : vol (q.lat m) = 0) :
    q.lat m = origin m.W (m.post unitR) := by
  let p : Series s unitR := Series.wire unitR 0
  let d := Board.box p q
  have hp : vol (p.lat m) = 0 := p.vol_zero m (Series.gem_wire _)
  rw [← Series.lat_wire_zero]
  apply eq_of_call_zero (hp.trans h.symm)
  rw [d.call_fee m _ hp]
  rw [Series.vol_lat, ← map_zero (algebraMap ℝ (RealGerm m.W.U)), trim_tendsto_iff] at h
  have he := ((tendsto_const_nhds (x := (0:ℝ))).max h).add (d.tends_softness m (h := 0) le_rfl)
  rw [max_self, add_zero] at he
  apply (trim_mono _).trans ((trim_tendsto_iff.mpr he).le.trans (map_zero _).le)
  refine .of_forall fun j => soft_max (softness_pos ..) ?_
  have hp' := (Series.gem_wire (s := s) (X := unitR) 0 (m.ix j)).vol (m.W.bell j)
  have hh := heat_exp (m.W.bell j) 0 (p.tile (m.ix j)) (q.tile (m.ix j)) (d.bin _) 0
  dsimp only at hh
  rw [fee_scalar, fee_scalar, hp', zero_div, Real.exp_zero, sub_zero] at hh
  exact hh

omit [Sound] in
lemma exp_tail {C z t : ℝ} (hz : 0 ≤ z) (ht : 0 ≤ t)
    (h : ∀ d : ℝ, 0 < d → C ≤ d * Real.exp ((z / (2*d) - t) / d)) :
    C ≤
      let d := Real.sqrt z
      2 * d * Real.exp (-t / d) := by
  rcases eq_or_lt_of_le hz with rfl|hz
  · simp only [Real.sqrt_zero, mul_zero, zero_mul]
    refine le_of_forall_pos_le_add (fun d hd => ?_)
    rw [zero_add]
    apply (h d hd).trans
    rw [zero_div, zero_sub]
    exact mul_le_of_le_one_right hd.le <|
      Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ht) hd.le)
  · let d := Real.sqrt z
    change C ≤ 2 * d * Real.exp (-t / d)
    have hd : 0 < d := Real.sqrt_pos.mpr hz
    have hd2 : d^2 = z := Real.sq_sqrt hz.le
    apply (h d hd).trans
    rw [show (z / (2*d) - t) / d = 1/2 + -t / d by rw [← hd2]; field_simp; ring,
      Real.exp_add, mul_comm 2 d, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hd.le
    apply mul_le_mul_of_nonneg_right _ (Real.exp_pos _).le
    nlinarith [Real.add_one_le_exp (-(1/2)),
      Real.exp_add (1/2) (-(1/2)), Real.exp_pos (1/2),
      show Real.exp (1/2 + -(1/2)) = 1 by simp]

namespace Figure
variable (hm : m.OK)
include hm

lemma pt_eq {p q : Figure s X} (h : p.lat m = q.lat m) :
    p.pt m = q.pt m := by
  apply Component.ext
  rw [val_pt p m hm, val_pt q m hm, h]

lemma pt_vol (p : Figure s X) : vol (p.pt m) = 0 := by
  apply (HeightGroup.strictMono_liftH (H := RealGerm m.W.U)).injective
  rw [Component.liftH_vol, map_zero, val_pt p m hm, p.vol_lat m]

variable [Frames]

lemma pt_wire_zero (hX : X.Warm) :
    (wire hX 0).pt m = spaceO _ _ := by
  apply Component.ext
  rw [val_pt _ _ hm]
  exact Series.lat_wire_zero m

lemma call_decay (hX : X.Warm) (c : ∀ i, Config (X i)) (a b : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    call (spaceO _ _) ((signed hX c a b).pt m) t ≤
      let d := Real.sqrt (X.rate / 2 * (a^2 + b^2))
      2 * d * Real.exp (-t / d) := by
  let p := signed hX c 0 0
  let q := signed hX c a b
  have hp : p.pt m = spaceO _ _ := by
    rw [← pt_wire_zero m hm hX]
    exact pt_eq m hm (Series.lat_diag m c 0)
  rw [← hp]
  have := hX.hasRate.nonneg
  apply exp_tail (by positivity) ht
  intro h hh
  let d : Panel p q := .box _ _

  have hw := d.tends_softness m hh.le
  have hu : Tendsto (fun j =>
      s.eps (m.ix j) ^ 2 * Real.log (Fintype.card (X (m.ix j)))) m.W.U (𝓝 X.rate) :=
    Tendsto.comp hX.hasRate m.follows
  refine le_of_tendsto_of_tendsto' (tends_fee m hm p q d t)
    (hw.mul ((((((hu.div_const 2).mul_const (a^2+b^2)).div_const (2*h)).sub_const t).div hw
      hh.ne').rexp)) ?_
  intro j
  exact signed_tail (c _) a b _ _ t hh (d.bin _)

end Figure

/-! ## Basic laws -/

open Figure
variable {Y : ThermalReg s.thermalScale}

lemma pt_call_eq (hm : m.OK) {p p' : Figure s X} {q q' : Figure s Y}
    (h : call (p.lat m) (p'.lat m) = call (q.lat m) (q'.lat m)) :
    call (p.pt m) (p'.pt m) = call (q.pt m) (q'.pt m) := by
  funext r
  apply (HeightGroup.strictMono_liftH (H := RealGerm m.W.U)).injective
  rw [lift_call m hm, lift_call m hm, h]

lemma pt_cell (hm : m.OK) {p : Figure s X} {x : Cell m.W (m.post X)} :
    p.pt m = x.point ↔ p.lat m = x.val := by
  rw [← p.val_pt m hm]
  exact ⟨fun e => by rw [e], Component.ext⟩

lemma pt_cell_run [HasCellAction] (hm : m.OK) {p : Figure s X} {q : Figure s Y}
    {x : Cell m.W (m.post X)} {e : m.post X ⇝ m.post Y}
    (h : p.pt m = x.point) (k : q.lat m = e.act (p.lat m)) :
    q.pt m = (run e x).point := by
  rw [pt_cell m hm, k, Cell.run_val, (pt_cell m hm).mp h]

theorem Model.OK.basic [Frames] [HasInterchange] [HasCellAction] (hm : m.OK) : Basic m where
  vol_pt := pt_vol m hm
  call_prod_right _ _ _ := pt_call_eq m hm (Series.call_prod_right ..)
  call_prod_left _ _ _ := pt_call_eq m hm (Series.call_prod_left ..)
  call_relabel _ _ _ := pt_call_eq m hm (Series.call_relabel ..)
  call_wing _ _ _ := pt_call_eq m hm (Series.call_wing ..)
  pt_relabel_refl _ := rfl
  pt_relabel_trans _ _ _ := rfl
  pt_relabel_prod _ _ _ _ := rfl
  pt_swap _ _ := pt_eq m hm (Series.lat_swap ..)
  pt_assoc _ _ _ := pt_eq m hm (Series.lat_assoc ..)
  pt_unit_right _ := pt_eq m hm (Series.lat_unit_right ..)
  pt_signed_le _ c d _ _ h :=
    pt_eq m hm (congrArg (·.lat m) (Series.signed_le c d h))
  pt_wing_signed _ _ _ _ := pt_eq m hm (Series.lat_wing_signed ..)
  pt_relabel_signed _ _ c d e _ _ h :=
    pt_eq m hm (Series.lat_relabel_signed m c d e (fun k => (h.not_gt k).elim))
  exists_signed_relabel _ _ c d h := by
    choose e he using fun i => walsh_reindex (c i) (d i) (h i)
    exact ⟨e, fun _ _ => pt_eq m hm (Series.lat_relabel_signed m c d e (fun _ => he))⟩
  pt_prod_signed _ _ _ _ _ _ := pt_eq m hm (Series.lat_prod_signed ..)
  pt_signed_diag _ _ _ := pt_eq m hm (Series.lat_diag ..)
  pt_signed_zero hX h c a b := by
    apply eq_of_call_zero
    · rw [pt_vol m hm, vol_spaceO]
    simpa [h] using call_decay m hm hX c a b (t := 0) le_rfl
  call_signed_decay := call_decay m hm
  pt_wire_zero := pt_wire_zero m hm
  small_wire _ _ := by
    rw [val_pt _ _ hm]
    exact Series.small_wire ..
  pt_cell_prod hx hy := (pt_cell m hm).mpr
    (Series.lat_cell_prod ((pt_cell m hm).mp hx) ((pt_cell m hm).mp hy))
  pt_cell_relabel hx _ := pt_cell_run m hm hx (Series.lat_relabel ..)
  pt_cell_wing hx _ := pt_cell_run m hm hx (Series.lat_wing ..)
  pt_cell_prod_wing hx _ := pt_cell_run m hm hx (Series.lat_prod_wing ..)
