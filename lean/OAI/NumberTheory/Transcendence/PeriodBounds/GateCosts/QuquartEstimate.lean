module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.RationalSurcharge
public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.SingularDrift
public import OAI.NumberTheory.Transcendence.PeriodBounds.OperatorBounds.AmbientSpaces
public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Cell
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.VolumeLimit
import OAI.NumberTheory.Transcendence.Schanuel.ThermalPrice.Scale
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.CellProduct


@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open Tensor Flat OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Shear Spectrum OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Matrix hiding vec
open Filter Topology

open Circuit
open scoped Classical

section resize

private lemma re_dilate {t d : ℝ} {v : Profile} {P : Thermal t}
    (hp : ThermalInput.RationalPriceBound P v) (hc : Conic v) (hd : 0 < d) :
    ThermalInput.RationalPriceBound (P.dilate hd rfl) v := by
  intro X _ _ L x hx
  have a : v.ρ (L.map (d⁻¹ • ·)) x ^ d = v.ρ L x := by
    by_cases h : x = 0
    · simp [h, v.zero, Real.zero_rpow hd.ne']
    have e := Conic.log_smul hc L x id (inv_pos.mpr hd).le
    simp only [Layout.map_id, id_eq] at e
    rw [← v.rpow_log _ h, ← Real.rpow_mul (by positivity), e,
      mul_comm _ d, mul_inv_cancel_left₀ hd.ne', v.rpow_log _ h]
  rw [P.dilate_ρ]
  refine (Real.rpow_le_rpow (P.nonneg ..) (hp _ x hx) hd.le).trans ?_
  rw [Real.mul_rpow (v.nonneg ..) (Real.rpow_nonneg (eu_nonneg _) _), a,
    ← Real.rpow_mul (eu_nonneg _), mul_comm t]

private def productLayout (X Y : Type) (y z : ℝ) : Layout ℝ (X × Y) :=
  (Layout.atom y _).prod (.atom z _)

private lemma packet_dilate {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    [DecidableEq X] [DecidableEq Y]
    {t d : ℝ} (hd : 0 < d) (y z : ℝ) (B : Matrix (X × Y) (X × Y) ℂ)
    (P : Thermal t) (side : Side) :
    (packet (productLayout X Y (d*y) (d*z)) (d*y) B).vol ⟨_,P.dilate hd rfl,side⟩ =
      d * (packet (productLayout X Y y z) y B).vol ⟨_,P,side⟩ := by
  have ht : Tendsto (fun r => d*r) atTop atTop :=
    tendsto_id.const_mul_atTop hd
  refine tendsto_nhds_unique ((Gen.tends_fee ..).comp ht)
    (((Gen.tends_fee ..).const_mul d).congr fun r => ?_)
  have eh : d⁻¹ • side.hub (d*r) = side.hub r := by
    ext i; fin_cases i <;> simp [Side.hub,loc]; field_simp
  have ew (w) : d⁻¹ • wall (d*w) = wall w := by
    ext i; fin_cases i <;> simp [wall,loc, inv_mul_cancel_left₀ hd.ne']
  rw [Function.comp_apply, Gen.fee_eq, Gen.fee_eq, Thermal.dilate_log]
  simp only [VolumeData.hub, packet, PortLayout.bank, productLayout, Layout.map_prod, Layout.map_atom, eh, ew]
  ring

end resize

variable (F : ThermalInput) (n : ℕ)

private def down (R : ℝ) : ℝ := (√(2^n) * ((R*F.k) * arc (R*F.k)))⁻¹

private lemma r_gt {R : ℝ} (hR : 2 ≤ R) : 1 < R*F.k :=
  one_lt_mul_of_lt_of_le (by linarith) F.k_one

private lemma d_pos {R : ℝ} (hR : 2 ≤ R) : 0 < down F n R := by
  have h := r_gt F hR
  have := arc_pos h
  unfold down
  positivity

variable [F.MatchedTemperature]

private lemma good_down {R a : ℝ} (hR : 2 ≤ R) (ha : 0 ≤ a) :
    ∀ᶠ i in F.b.U, Good (R*F.k) a (down F n R * F.b.t i) (pageLen F.B n i) := by
  have hd := d_pos F n hR
  have hg := r_gt F hR
  have lim : Tendsto (fun i => 100 * (R * F.k) * (down F n R * F.b.t i)) F.b.U (𝓝 0) := by
    simpa using (F.b.t_zero.const_mul (down F n R)).const_mul (100 * (R*F.k))
  filter_upwards [lim.eventually (ge_mem_nhds (span_pos hg a))] with i hi
  refine ⟨hg,ha,mul_pos hd (F.b.t_pos i),by positivity,hi,?_⟩
  have hv := arc_pos hg
  calc
    _ = (down F n R * √(2^n))^2 := by
        rw [ThermalInput.MatchedTemperature.charge,← step_len F n i,← mul_assoc, mul_pow _ (√_),
          Real.sq_sqrt (by positivity),mul_comm]
    _ ≤ _ := by
        have hk : 0 < R * F.k := by linarith
        rw [down,_root_.mul_inv_rev, mul_assoc,inv_mul_cancel₀ (by positivity),mul_one,inv_pow,
          ← one_div]
        gcongr; norm_num

def flick (r : OffDiagonal) (c : ℂ) :
    F.page n Quart ◇ F.page n Bit ⇝ F.page n Quart ◇ F.page n Bit :=
  F.zipG n Quart Bit ⨟ ride F n (ComplexGL.additive r.ne c) ⨟ invG (F.zipG n Quart Bit)

omit [F.MatchedTemperature] in
lemma flick_neg (r : OffDiagonal) (c : ℂ) : flick F n r (-c) = invG (flick F n r c) := by
  rw [flick, flick, invG_seq, invG_seq, invG_invG, ComplexGL.additive_neg, ride_inv]
  exact Circuit.seq_assoc .. |>.symm

omit [F.MatchedTemperature] in
lemma level_image_additive {X Y : Type} [Fintype X] [Fintype Y] [DecidableEq X] [DecidableEq Y]
    (f : ComplexGL X →* ComplexGL Y) {i j} (h : i ≠ j) (c : ℂ) :
    level (f (ComplexGL.additive h c)) = (f (ComplexGL.additive h c)).val := by
  let d (x : X) : ℂˣ := if x = i then Units.mk0 2 (by norm_num) else 1
  have e := ComplexGL.diag_additive h c d
  rw [show ((d i : ℂ) / d j * c) = c+c by simp [d,h.symm,two_mul], ComplexGL.additive_add,
    mul_inv_eq_iff_eq_mul] at e
  have p := congrArg (fun z => ComplexGL.drone (f z)) e
  simp only [map_mul, ComplexGL.drone_mul] at p
  have z : ComplexGL.drone (f (ComplexGL.additive h c)) = 0 := by linarith
  simp [level,z]

omit [F.MatchedTemperature] in
lemma flick_mat (r : OffDiagonal) (c : ℂ) (i : F.ι) :
    (flick F n r c).mat i = r.wave (pageLen F.B n i) c := by
  let f : ComplexGL PairIndex →* ComplexGL (F.page n PairIndex i) :=
    (spread F n i).comp (MonoidHom.pi fun _ => .id _)
  rw [flick, AdmissibleGate.mat_seq, AdmissibleGate.mat_seq, ride_mat]
  rw [show level (spread F n i fun _ => ComplexGL.additive r.ne c) = _ from level_image_additive f r.ne c]
  let e : (F.page n Quart ◇ F.page n Bit) i ≃ F.page n PairIndex i := rowZip _ Quart Bit i
  change e.symm.pmat ℂ * (f (ComplexGL.additive r.ne c)).val * e.pmat ℂ = _
  rw [Equiv.mul_pmat, Equiv.pmat_mul]
  rfl

def wallY (u : ℝ) (i : F.ι) : ℝ := F.k * u * F.b.step i

omit [F.MatchedTemperature] in
private lemma packet_inst {X : Type} (J J' : Fintype X) (d d' : DecidableEq X)
    [Nonempty X] (net : Layout ℝ X) (y : ℝ) (B : Matrix X X ℂ) (b : VolumeData) :
    (letI := J; letI := d; (packet net y B).vol b) =
      (letI := J'; letI := d'; (packet net y B).vol b) := by
  obtain rfl : J = J' := Subsingleton.elim ..
  obtain rfl : d = d' := Subsingleton.elim ..
  rfl

variable [Hot]

def Radiates {Q : Type} [Finite Q] [Nonempty Q] (u : ℝ)
    (x : Cell (F.b.env F.side F.price) (F.page n Q).post) : Prop :=
  x.Play (fun i => Gen.pulse (.atom (wallY F u i) _))

private def breadth (R a : ℝ) : ℝ := span (R*F.k) (a/R) / down F n R

omit [Hot] in
private lemma single (mp : ExteriorCost.MidpointBound) (r : OffDiagonal)
    {R u v a : ℝ} (hR : 2 ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (ha : 0 ≤ a) {c : ℂ} (hq : c ∈ (⊥ : Subfield ℂ)) (hb : ‖c‖ ≤ 1) (s : ℝ) (hs : 0 ≤ s) :
    ∀ᶠ i in F.b.U,
      (packet (productLayout (F.page n Quart i) (F.page n Bit i) (wallY F u i) (wallY F v i))
        (wallY F u i)
        ((Real.exp (-s/F.b.t i) : ℂ) •
          (flick F n r (Real.exp (-a*F.k)*c)).mat i)).vol ⟨_,F.price i,F.side i⟩ ≤
      15 * (breadth F n R a * Real.exp (-s / (8*breadth F n R a))) := by
  let d := down F n R
  have hd : 0 < d := d_pos F n hR
  have rp : 0 < R := by linarith
  filter_upwards [good_down F n hR (div_nonneg ha rp.le), ThermalInput.MatchedTemperature.glows (F := F)]
    with i hi ⟨prof,hp,hc,re⟩
  let tune : Tune := {
    toOffDiagonal := r, n := pageLen F.B n i, a := a/R, k := R*F.k, t := d*F.b.t i, s := d*s
    y := d * wallY F u i, z := d * wallY F v i, side := F.side i
    good := hi, strike := mul_nonneg hd.le hs
    gap := by
      have hk := F.k_pos
      have ht := F.b.step_pos i
      rw [← mul_sub, wallY, wallY, ← sub_mul, ← mul_sub, ThermalInput.MatchedTemperature.charge, abs_mul,
        abs_mul, abs_mul, abs_of_pos hd, abs_of_pos ht, abs_of_pos hk]
      calc
        _ ≤ d * (F.k * (4*R) * F.b.step i) := by
          gcongr
          exact (abs_sub _ _).trans (by linarith)
        _ = _ := by ring }
  have lum := lumen mp tune (re_dilate re hc hd) hp hc hq hb
  rw [show -tune.a*tune.k = -a*F.k by dsimp [tune]; field_simp,
      show -tune.s/tune.t = -s/F.b.t i by dsimp [tune]; field_simp] at lum
  apply le_of_mul_le_mul_left _ hd
  rw [← packet_dilate hd, flick_mat]
  refine (packet_inst ..).trans_le (lum.trans_eq ?_)
  have e : tune.h = d * breadth F n R a := by
    rw [breadth,mul_div_cancel₀ _ hd.ne']; rfl
  rw [Tune.tail,e,show tune.s = d*s from rfl,
    show -(d*s)/(8*(d*breadth F n R a)) = -s/(8*breadth F n R a) by field_simp]
  ring

local notation "E" => F.b.env F.side F.price
abbrev cpost (Q : Type) [Finite Q] [Nonempty Q] : ThermalReg (Env.thermalScale E) := (F.page n Q).post
local notation "XY" => cpost F n Quart ◇ cpost F n Bit

omit [Hot] in
private lemma vol_pulse_pair {X Y : Type}
    [Fintype X] [Nonempty X] [DecidableEq X]
    [Fintype Y] [Nonempty Y] [DecidableEq Y]
    (y z : ℝ) (b : VolumeData) :
    (Gen.pulse (productLayout X Y y z)).vol b = 0 := by
  rw [productLayout, ← Gen.pulse_prod, ← Gen.wire_pulse, ← Gen.wire_pulse, Gen.vol_prod,
    Gen.vol_wire, Gen.vol_wire, add_zero]

lemma flick_bound (mp : ExteriorCost.MidpointBound) (r : OffDiagonal)
    {R u v a : ℝ} (hR : 2 ≤ R) (hu : |u| ≤ R) (hv : |v| ≤ R)
    (ha : 0 ≤ a)
    {x : Cell E (cpost F n Quart)} {y : Cell E (cpost F n Bit)}
    (hx : Radiates F n u x) (hy : Radiates F n v y) :
    dist (run (X := Cell E) (A := XY) (B := XY)
      (flick F n r (Real.exp (-a*F.k))).toDoor (x ⊠ y)) (x ⊠ y) ≤
        √(2^n) * F.k * (R * ThermalSystem.peak * Real.exp (-a/(R * ThermalSystem.peak))) := by
  have play : (x ⊠ y).Play (fun i => Gen.pulse
      (productLayout (F.page n Quart i) (F.page n Bit i) (wallY F u i) (wallY F v i))) := by
    rw [Cell.pack_eq_tensor]
    exact Cell.Play.prod_pulse hx hy
  have mild : F.b.Mild (fun i => |wallY F u i| / F.b.eps i) := by
    refine (F.b.mild_const |F.k*u|).of_le fun i => ?_
    rw [wallY,abs_mul,abs_of_pos (F.b.step_pos i),div_le_iff₀ (F.b.eps_pos i)]
    exact mul_le_mul_of_nonneg_left (F.b.step_le i) (abs_nonneg _)
  let g (c : ℂ) : XY ⇝ XY := (flick F n r c).toDoor
  have pay {c : ℂ} (hq : c ∈ (⊥ : Subfield ℂ)) (hb : ‖c‖ ≤ 1) (s) (hs : 0 ≤ s) :
      ShiftedLattice.call (x ⊠ y) (run (g (Real.exp (-a*F.k)*c)) (x ⊠ y)) s ≤
        15 * (breadth F n R a * Real.exp (-s / (8*breadth F n R a))) := by
    refine packet_call play mild _ s ?_
    have h := single F n mp r hR hu hv ha hq hb s hs
    exact h.mono fun i hi => by rw [vol_pulse_pair,sub_zero]; exact hi
  have plus := pay (c := 1) (by simp) (by simp)
  have minus := pay (c := -1) (by simp) (by simp)
  rw [mul_one] at plus
  dsimp only [g] at minus
  rw [mul_neg_one, flick_neg] at minus
  have rg := r_gt F hR
  have bp : 0 < breadth F n R a := div_pos (span_pos rg _) (d_pos F n hR)
  refine (dist_bound _ _ bp plus minus).trans ?_
  have rp : 0 < R := by linarith
  have k := F.k_pos
  have bound := span_pay rg (div_nonneg ha rp.le)
  rw [← neg_div R, div_div] at bound
  rw [breadth,down,div_inv_eq_mul]
  calc
    _ = √(2^n) * F.k * R * (128 * span (R*F.k) (a/R) * arc (R*F.k)) := by ring
    _ ≤ _ := (mul_le_mul_of_nonneg_left bound (by positivity)).trans_eq (by ring)

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
