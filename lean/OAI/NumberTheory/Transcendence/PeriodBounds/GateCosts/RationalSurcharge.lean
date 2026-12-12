module

public import OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts.TemperatureCondition
public import OAI.NumberTheory.Transcendence.Schanuel.Shear.Gram
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.GramBound
import OAI.NumberTheory.Transcendence.Schanuel.Presentation.Holomorphic
import OAI.NumberTheory.Transcendence.PeriodBounds.FlagTests.FieldUpperBound
import Mathlib.Analysis.Matrix.Order

/-!
# Cold surcharge for rational data

Like OAI.NumberTheory.Transcendence.PeriodRelations.Score.Gram, but rational-only comparisons.
Approximate row whitening by rational row changes.
Use this as in Shear.FlagInterpolation to estimate switch volumes;
we adapt half-echo and strikes for rationality.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
open Tensor Flat OAI.NumberTheory.Transcendence.Schanuel Presentation ThermalPrice Shear Spectrum OAI.NumberTheory.Transcendence.PeriodRelations.Score
open Matrix hiding vec
open Filter Topology

local notation "F" => (⊥ : Subfield ℂ)

section row
variable {X : Type} [Fintype X] [Nonempty X] [DecidableEq X]
    (g : Gen X)

private def up {X Y : Type} (A : Matrix X Y ℝ) : Matrix X Y ℂ :=
  A.map Complex.ofRealHom

omit [Nonempty X] in
open scoped MatrixOrder in
private lemma real_whitening (h : ∀ i j, g.mat i j ∈ F) :
    ∃ A : Matrix X X ℝ, (up A).det ≠ 0 ∧
      (up A * g.mat) * (up A * g.mat)ᴴ = 1 := by
  let M := g.mat.map Complex.re
  have e : up M = g.mat := by
    ext i j
    have hx : g.mat i j ∈ Complex.ofRealHom.fieldRange :=
      bot_le (a := Complex.ofRealHom.fieldRange) (h i j)
    obtain ⟨x,hx⟩ := hx
    simp [up,M, ← hx]
  obtain ⟨B,hb⟩ := CStarAlgebra.nonneg_iff_eq_mul_star_self.mp
    (Matrix.posSemidef_self_mul_conjTranspose M).nonneg
  have k : g.mat * g.matᴴ = up B * (up B)ᴴ := by
    rw [← e]
    ext i j
    have z := congrArg (fun A => (A i j : ℂ)) hb
    simpa [Matrix.mul_apply, up, Matrix.star_eq_conjTranspose] using z
  have v := (LogSVD.choose _ g.surj).gram_det_ne_zero
  rw [k, det_mul] at v
  have u : IsUnit B.det := by
    apply isUnit_iff_ne_zero.mpr
    intro h
    apply (mul_ne_zero_iff.mp v).1
    exact (Complex.ofRealHom.map_det B).symm.trans (by rw [h,map_zero])
  have j : up B⁻¹ * up B = 1 := by
    rw [up, up, ← Matrix.map_mul, nonsing_inv_mul _ u, Matrix.map_one] <;> simp
  refine ⟨B⁻¹,det_ne_zero_of_right_inverse j,?_⟩
  rw [conjTranspose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc g.mat, k,
    Matrix.mul_assoc (up B), ← conjTranspose_mul, j,
    conjTranspose_one, Matrix.mul_one,j]

variable {t : ℝ} {P : Thermal t} {v : Profile} (side : Side)

omit [DecidableEq X] in
private lemma eu_upper (hp : ThermalInput.RationalPriceBound P v) (hv : v.Tight) (h : ∀ i j, g.mat i j ∈ F)
    {s : _} (hs : IsScore g.portLayout.net s) :
    (g.thaw t s).vol ⟨_,P,side⟩ ≤
      g.coldVolume v side s + t * (Real.log (eu (vec g.mat)) - Real.log (Fintype.card X) / 2) := by
  refine le_of_tendsto_of_tendsto' (Gen.tends_fee ..)
    ((g.tendsto_coldVolume hv hs side).add_const _) fun R => ?_
  rw [Gen.thaw_fee]
  have c := PeriodBounds.FlagTests.thermal_upper_field P v (F).subtype (F).subtype
    (fun L U => hp L _ (fun i => (U i).property))
    (g.portLayout.score_scene hs (side.hub R) X) (fun x => ⟨vec g.mat x,h _ _⟩)
  exact (sub_le_sub c le_rfl).trans_eq (by ring!)

private lemma eu_move (hp : ThermalInput.RationalPriceBound P v) (hv : v.Tight) (h : ∀ i j, g.mat i j ∈ F)
    {s : _} (hs : IsScore g.portLayout.net s) (A : Matrix X X ℂ) (ha : ∀ i j, A i j ∈ F)
    (hn : A.det ≠ 0) :
    (g.thaw t s).vol ⟨_,P,side⟩ + t * Real.log ‖A.det‖ / Fintype.card X ≤
      g.coldVolume v side s +
        t * (Real.log (eu (vec (A * g.mat))) - Real.log (Fintype.card X) / 2) := by
  have d : Surj A := Matrix.mulVec_surjective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det .. |>.mpr (isUnit_iff_ne_zero.mpr hn))
  have e : (g.push A d).thaw t s = (g.thaw t s).push A d := by
    refine (Gen.mk.injEq ..).mpr ⟨rfl,heq_of_eq ?_⟩
    ext i j
    simp [Gen.thaw, Gen.push, Matrix.mul_apply, Finset.mul_sum, mul_left_comm]
  have q := eu_upper (g.push A d) side hp hv
    (fun _ _ => (F).sum_mem (fun _ _ => (F).mul_mem (ha _ _) (h _ _))) hs
  rw [e, Gen.vol_push, g.coldVolume_push v hs] at q
  exact q

private lemma gram_upper (hp : ThermalInput.RationalPriceBound P v) (hv : v.Tight) (h : ∀ i j, g.mat i j ∈ F)
    {s : _} (hs : IsScore g.portLayout.net s) :
    (g.thaw t s).vol ⟨_,P,side⟩ ≤
      g.coldVolume v side s + t * depth g.mat / Fintype.card X := by
  obtain ⟨W,hd,hw⟩ := real_whitening g h
  have dep := depth_mul_of_surjective
    (mulVec_surjective_iff_exists_right_inverse.mpr ⟨_,hw⟩)
  rw [depth_of_iso _ hw, depth_square] at dep
  have iso := Gen.eu_sq_iso hw
  have dense : DenseRange (fun A : Matrix X X ℚ => A.map (Rat.cast : ℚ → ℝ)) :=
    DenseRange.piMap (fun _ : X => DenseRange.piMap fun _ : X => Rat.denseRange_cast)
  let : FrechetUrysohnSpace (Matrix X X ℝ) := inferInstanceAs (FrechetUrysohnSpace (X → X → ℝ))
  have co : Continuous (fun a => Complex.ofRealHom a) := Complex.continuous_ofReal
  obtain ⟨w,hq,ht⟩ := mem_closure_iff_seq_limit.mp (dense W)
  have cd : Continuous (fun A : Matrix X X ℝ => (up A).det) := by unfold up; fun_prop
  have ce : Continuous (fun A : Matrix X X ℝ => eu (vec (up A * g.mat))) := by
    unfold up vec; fun_prop
  have m :
      (g.thaw t s).vol ⟨_,P,side⟩ + t * Real.log ‖(up W).det‖ / Fintype.card X ≤
        g.coldVolume v side s + t * (Real.log (eu (vec (up W * g.mat))) - Real.log (Fintype.card X) / 2) := by
    have ne : eu (vec (up W * g.mat)) ≠ 0 := by
      intro h
      rw [h] at iso
      linarith [(show (0:ℝ) < Fintype.card X from by positivity)]
    apply le_of_tendsto_of_tendsto
      (tendsto_const_nhds.add ((((cd.tendsto W |>.comp ht).norm.log
        (norm_ne_zero_iff.mpr hd)).const_mul _).div_const _))
      (tendsto_const_nhds.add ((((ce.tendsto W |>.comp ht).log ne).sub_const _).const_mul _))
    filter_upwards [(cd.tendsto W |>.comp ht).eventually_ne hd] with i hi
    refine eu_move g side hp hv h hs (up (w i)) (fun a b => ?_) hi
    obtain ⟨B,hB⟩ := hq i
    rw [← hB]
    simp [up]
  rw [show Real.log ‖(up W).det‖ = -depth g.mat by linarith, ← iso, Real.log_pow] at m
  rw [← iso]
  push_cast at m
  linear_combination m

end row

open Real
open scoped Classical

-- The dial construction and rational strike lemma adapted from
-- OAI.NumberTheory.Transcendence.Schanuel.Shear.Flare.

private def dial (r : Tune) := keys (fun x => r.row x / r.t)

private lemma dial_surj (r : Tune) : Surj (dial r) :=
  Matrix.mulVec_surjective_iff_exists_right_inverse.mpr ⟨_, keys_mul_neg _⟩

private lemma dial_det (r : Tune) :
    r.t * log ‖(dial r).det‖ = ∑ x, r.row x := by
  rw [dial, det_keys, Complex.norm_real, Real.norm_of_nonneg (exp_pos _).le, log_exp,
    ← Finset.sum_div, mul_div_cancel₀ _ r.good.t_pos.ne']

private lemma reef_rat (r : Tune) {d z : ℂ} (hd : d ∈ F) (hz : z ∈ F) :
    ∀ x y, (r.shearPacket d z).mat x y ∈ F := by
  rintro x ⟨y,b⟩
  simp only [Tune.shearPacket, packet, switch, OffDiagonal.wave, tensorMatrix, Matrix.of_apply]
  split
  · rw [Matrix.smul_apply, smul_eq_mul, of_apply]
    refine (F).mul_mem hz ((F).prod_mem fun i _ => ?_)
    rw [OffDiagonal.shear_apply]
    apply (F).add_mem
    · split <;> simp
    · split <;> simp [hd]
  · split <;> simp

private lemma lumen_rat (mp : ExteriorCost.MidpointBound) (r : Tune) {P : Thermal r.t} {v : Profile}
    (hp : ThermalInput.RationalPriceBound P v) (hv : v.Tight) (hc : Conic v)
    {d : ℂ} (hd : d ∈ F) (hb : ‖d‖ ≤ r.echo)
    (hz : (exp r.decayExponent : ℂ) ∈ F) :
    (r.shearPacket (r.echo * d) (exp (-r.s/r.t))).vol ⟨_, P, r.side⟩ ≤ 15 * r.tail := by
  let g := r.shearPacket d (exp r.decayExponent)
  let B := g.thaw r.t r.col
  have push : r.shearPacket (r.echo * d) (exp (-r.s/r.t)) =
      B.push (dial r) (dial_surj r) := by
    refine (Gen.mk.injEq ..).mpr ⟨rfl, heq_of_eq ?_⟩
    change (r.shearPacket _ _).mat = _
    apply Matrix.ext
    rintro x ⟨y,b⟩
    rw [r.weightSum_shearPacket, Tune.weightSum, dial, keys, Matrix.diagonal_mul, Gen.thaw_mat,
      add_div, exp_add, Complex.ofReal_mul]
    unfold g; ring
  rw [push, Gen.vol_push]
  have hu := gram_upper g r.side hp hv (reef_rat r hd hz) (r.col_score ..)
  have hl := r.switch_bound mp hv hc d (exp r.decayExponent)
  have hm := r.surcharge d hb
  dsimp only
  rw [dial_det]
  linarith

private lemma reef_mono (r : Tune) (d : ℂ) (b : VolumeData) {p q : ℝ} (h : p ≤ q) :
    (r.shearPacket d (exp p)).vol b ≤ (r.shearPacket d (exp q)).vol b := by
  refine le_of_tendsto_of_tendsto' (Gen.tends_fee ..) (Gen.tends_fee ..) fun R => ?_
  let g := r.shearPacket d (exp q)
  let L := (Layout.atom (b.hub R) (PairWord r.n)).prod g.portLayout.bank
  let w (x : PairWord r.n × g.portLayout.port) : ℂ := if x.2.2 then exp (p-q) else 1
  have sm (x) : ‖w x‖ ≤ 1 := by
    unfold w
    split
    · rw [Complex.norm_of_nonneg (exp_pos _).le]
      exact exp_le_one_iff.mpr (sub_nonpos.mpr h)
    · exact (norm_one).le
  have e : vec (r.shearPacket d (exp p)).mat = fun x => w x * vec g.mat x := by
    funext ⟨x,y,b⟩
    cases b <;> simp [vec, g, Tune.shearPacket, packet, switch, w, ← mul_assoc, ← Complex.exp_add]
  have hw : L.Pure w := by
    unfold L g
    rw [Tune.shearPacket_bank]
    exact Layout.At.pure (s := wall r.y) fun _ _ eq => by
      unfold w
      rw [eq.2.2 rfl]
  rw [Gen.fee_eq, Gen.fee_eq]
  refine sub_le_sub (Real.log_le_log (b.price.pos _ (Gen.vec_ne _)) ?_) le_rfl
  rw [e]
  exact b.price.mask hw sm _

-- From rational parameters on an interval to its endpoint.
private lemma price_ivt (a : ℝ) (ha : 0 < a) {p : ℝ → ℝ} (cp : ContinuousAt p a)
    {f : ℝ → ℝ} (cf : Continuous f) (hf : ∀ x, x < a → f a < f x) (m : ℝ)
    (h : ∀ x ∈ Set.Icc 0 a, (f x : ℂ) ∈ F → m ≤ p x) :
    m ≤ p a := by
  by_contra! bad
  obtain ⟨b,c,hbc,k⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    (inter_mem ((cp.tendsto.eventually_lt_const bad)) (lt_mem_nhds ha))
  obtain ⟨y,by',ya⟩ := exists_between hbc.1
  obtain ⟨q,q₀,q₁⟩ := exists_rat_btwn (hf _ ya)
  obtain ⟨x,hx,hq⟩ := intermediate_value_Icc' ya.le cf.continuousOn ⟨q₀.le,q₁.le⟩
  obtain ⟨lt,pos⟩ := k ⟨by'.trans_le hx.1,hx.2.trans_lt hbc.2⟩
  exact not_lt_of_ge (h x ⟨le_of_lt pos,hx.2⟩ (by rw [hq]; simp)) lt

private lemma lumen_echo (mp : ExteriorCost.MidpointBound) (r : Tune) {P : Thermal r.t} {v : Profile}
    (hp : ThermalInput.RationalPriceBound P v) (hv : v.Tight) (hc : Conic v)
    {d : ℂ} (hd : d ∈ F) (hb : ‖d‖ ≤ r.echo) :
    (r.shearPacket (r.echo * d) (exp (-r.s/r.t))).vol ⟨_, P, r.side⟩ ≤ 15 * r.tail := by
  rcases eq_or_lt_of_le r.strike with eq|pos
  · exact lumen_rat mp r hp hv hc hd hb (by simp [Tune.decayExponent, ← eq])
  have ht := r.good.t_pos
  refine price_ivt r.s pos (p := fun s => 15 * (r.h * exp (-s/(8*r.h)))) (by fun_prop)
    (f := fun s => exp (-s/(2*r.t))) (by fun_prop) ?_ _ ?_
  · intro x hx; gcongr
  · intro x hx hxq
    let u := { r with s := x, strike := hx.1 }
    have ge : -r.s/r.t ≤ -x/r.t := by gcongr; exact hx.2
    exact (reef_mono _ _ _ ge).trans (lumen_rat mp u hp hv hc hd hb hxq)

lemma lumen (mp : ExteriorCost.MidpointBound) (r : Tune) {P : Thermal r.t} {v : Profile}
    (hp : ThermalInput.RationalPriceBound P v) (hv : v.Tight) (hc : Conic v)
    {c : ℂ} (hq : c ∈ F) (hb : ‖c‖ ≤ 1) :
    (r.shearPacket (exp (-r.a*r.k) * c) (exp (-r.s/r.t))).vol ⟨_, P, r.side⟩ ≤ 15 * r.tail := by
  rcases eq_or_lt_of_le r.good.a_nn with eq|pos
  · have : exp (-r.a*r.k) = r.echo := by simp [Tune.echo, ← eq]
    rw [this]
    exact lumen_echo mp r hp hv hc hq (by simpa [Tune.echo, ← eq] using hb)
  have ss := slack_pos
  have arc := arc_pos r.good.k_gt
  have sp := span_pos r.good.k_gt r.a
  have k := r.good.k_pos
  refine price_ivt r.a pos
    (p := fun a => 15 * (span r.k a * exp (-r.s/(8*span r.k a)))) ?_
    (f := fun a => -exp (-r.a*r.k + a*r.k/2)) (by fun_prop) ?_ _ ?_
  · have ct : ContinuousAt (span r.k) r.a := by unfold span; fun_prop
    fun_prop (disch := positivity)
  · intro x hx; gcongr
  · intro x hx hr
    rw [Complex.ofReal_neg, neg_mem_iff] at hr
    have hs : span r.k r.a ≤ span r.k x := by unfold span; gcongr; exact hx.2
    have good : Good r.k x r.t ↑r.n :=
      { r.good with a_nn := hx.1, short := r.good.short.trans hs }
    let u := {r with a := x, good := good}
    let e := exp (-r.a*r.k + x*r.k/2)
    have he : e ≤ u.echo := exp_le_exp.mpr
      (show _ ≤ -(x*r.k)/2 by linarith [mul_le_mul_of_nonneg_right hx.2 k.le])
    have ef : exp (-r.a*r.k) = u.echo * e := by
      change _ = exp (-(x*r.k)/2) * exp _
      rw [← exp_add]
      congr 1; ring
    have bd : ‖(e:ℂ)*c‖ ≤ u.echo := by
      rw [norm_mul, Complex.norm_of_nonneg (exp_pos _).le]
      exact (mul_le_of_le_one_right (exp_pos _).le hb).trans he
    rw [ef, Complex.ofReal_mul,mul_assoc]
    exact lumen_echo mp u hp hv hc ((F).mul_mem hr hq) bd

end OAI.NumberTheory.Transcendence.PeriodBounds.GateCosts
