module

public import OAI.NumberTheory.Langlands.LatticeModifications.Test.RF
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Positive
public import OAI.NumberTheory.Langlands.Price.InitialAPI
public import OAI.NumberTheory.Langlands.Price.RelationAPI
public import OAI.NumberTheory.Langlands.LatticeModifications.Lab.Tilt
public import OAI.NumberTheory.Langlands.Probe.RFAPI.ProbeRF
public import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Trace
import OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof.Euler
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.BenchEuler
import OAI.NumberTheory.Langlands.BenchFare
import OAI.NumberTheory.Langlands.LatticeModifications.Lab.StencilCone
import Mathlib.Topology.Algebra.MvPolynomial
import OAI.NumberTheory.Langlands.Price.Display
import OAI.NumberTheory.Langlands.Price.PolyHolo

/-!
# Fare recovery by staged pencils
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
open DG Lab _root_.Filter Topology _root_.CategoryTheory

variable [Supply] [RoofLaw] [Probe.PricingAPI] [Probe.RFAPI] [TariffLaw] [PianoLaw]
    {ι : Type} {S : Test ι} {d : ℕ} {C : DGCat.{0}} [Stable C] (r : S.Rich d)
    (P : {p : Price C.triCat // p.Complete}) {h : S.Feasible C}

private abbrev labelPoint (u : S.Packet) := -rc (qr (S.label u))

private structure Tap (d : ℕ) (P : Price C.triCat) (h : S.Feasible C)
    (u : S.Packet) (v : ι → ℝ) : Prop where
  fare (X) : P.fare ((S.atPacket C u).obj X) = (S.venue P h).P.fare (labelPoint u) X
  ge {τ : ℂ} (ht : 0 < τ.im) {p X} :
    ((S.venue P h).P.price (labelPoint u + τ • rc v)).Ge p X →
    P.Ge (p - d * Probe.angle τ 0) ((S.atPacket C u).obj X)
  low {τ : ℂ} (ht : 0 < τ.im) {p X} :
    ((S.venue P h).P.price (labelPoint u + τ • rc v)).Low p X →
    P.Low (p + d * (1-Probe.angle τ 0)) ((S.atPacket C u).obj X)

omit [Supply] [RoofLaw] [Probe.PricingAPI] [Probe.RFAPI] [TariffLaw] [PianoLaw] in
private theorem mem_tilt {L : Lab ι} {z b} {τ : ℂ}
    (hz : z ∈ L.ctube) (hb : L.Pos b) (ht : 0 < τ.im) : z + τ • rc b ∈ L.tube := by
  rw [mem_tube, map_add, im_smul, im_rc, re_rc, smul_zero, zero_add]
  exact (mem_ctube.mp hz).add_pos (hb.smul ht)

omit [Supply] [RoofLaw] [Probe.PricingAPI] [Probe.RFAPI] [TariffLaw] [PianoLaw] in
private theorem mem_real (L : Lab ι) (x : ι → ℝ) : -rc x ∈ L.ctube := by
  rw [mem_ctube, map_neg, im_rc, neg_zero]
  exact L.nn_zero

include r

open Probe in
private theorem tap {u} (hu : S.rank u = 1) {b} (hb : S.cone.Pos (qr b)) :
    Tap d P.val h u (qr b) := by
  have bench : (S.venue P.val h).P.Bench d := (r.priced P.property).bench
  let s : Stencil Unit ι := ⟨S.label u, fun _ => b⟩
  have route (τ : ℂ) : s.route (pt τ) = labelPoint u + τ • rc (qr b) := by
    rw [Route.formula, Stencil.route_zero, Stencil.route_lin,
      ← Euler.map_axis_expansion _ (pt τ),
      Fintype.sum_unique, ← rc_axis, cx_rc, rx_axis, Stencil.mat_axis]
    rfl
  obtain ⟨g,k,⟨p⟩⟩ := r.pencil s (fun _ => hb)
  obtain ⟨l,rfl⟩ : ∃ l, g = one l := ⟨g (),funext (by rintro ⟨⟩; rfl)⟩
  have le : (l:ℝ) ≤ d := by exact_mod_cast k ()
  obtain ⟨v,hv,lab,ev⟩ := eval_iso (C := C) p.staged (pt 0)
  rw [show pt (0:ℚ) = 0 from rfl, Stencil.label_zero] at lab
  obtain ⟨i⟩ := Supply.iso r.toRanked lab (hv.trans hu.symm)
  let F := p.arm.pre C
  let j (X) : (tests _ _ _ (pt 0)).obj (F.obj X) ≅ (S.atPacket C u).obj X :=
    (ev X).some ≪≫ X.h.mapIso i
  have mem := mem_real S.cone (qr (S.label u))
  have up {τ : ℂ} (ht : 0 < τ.im) : pt τ ∈ upper := fun _ => ht
  have disp {τ : ℂ} (ht : 0 < τ.im) :
      ((S.venue P.val h).P.price (labelPoint u + τ • rc (qr b))).Display
        (price (one l) P (pt τ)) F.h := by
    rw [← route]
    exact p.display r P (up ht) (by rw [route]; exact mem_tilt mem hb ht)
  constructor
  · intro X
    rw [← P.val.fare_iso (j X)]
    let w (t : ℝ) := (t : ℂ) * Complex.I
    have hw {t} (ht : 0 < t) : 0 < (w t).im := by simpa [w]
    have lim : Tendsto w (𝓝[>] 0) (𝓝[Price.uhp] (-↑(0:ℚ))) := by
      rw [show -↑(0:ℚ) = w 0 by simp [w]]
      exact ((show Continuous w by unfold w; fun_prop).continuousAt.continuousWithinAt
        |>.tendsto_nhdsWithin (fun _ ht => hw ht))
    have lim2 : Tendsto (fun t => labelPoint u + w t • rc (qr b)) (𝓝[>] 0)
        (𝓝[S.cone.tube] (labelPoint u)) := by
      apply tendsto_nhdsWithin_iff.mpr
      refine ⟨?_, eventually_mem_nhdsWithin.mono fun t ht => mem_tilt mem hb (hw ht)⟩
      simpa using (((tendsto_nhdsWithin_iff.mp lim).1.smul_const (rc (qr b))).const_add
        (labelPoint u))
    refine tendsto_nhds_unique_of_eventuallyEq ((RFAPI.limit ..).comp lim)
      ((bench.tendsto_fare mem X).comp lim2) ?_
    filter_upwards [self_mem_nhdsWithin] with t ht
    have D := disp (hw ht)
    exact Fare.ext (D.mass _) (D.charge _) (fun p => D.r p _)
  · intro τ ht a X f q hq
    refine P.val.high_iso
      ((model _ _).eval_ge (up ht) (pt 0) ((disp ht).ge_iff.mpr f) ?_) (j X)
    simp only [right,real,pt,one,Fintype.sum_unique,Rat.cast_zero]
    exact hq.trans_le (sub_le_sub_left
      (mul_le_mul_of_nonneg_right le (angle_pos ht _).le) _)
  · intro τ ht a X f
    refine P.val.low_iso (P.val.low_mono
      ((model _ _).eval_low (up ht) (pt 0) ((disp ht).low f)) ?_) (j X)
    simp only [left,real,pt,one,Fintype.sum_unique,Rat.cast_zero]
    gcongr
    exact sub_nonneg.mpr (angle_lt_one ht _).le

variable {σ : Type}

omit [Supply] [RoofLaw] [Probe.PricingAPI] [Probe.RFAPI] [TariffLaw] [PianoLaw] r in
private theorem fits_route {L : Lab ι} (p : Route σ ι) {w}
    (hp : ∀ᶠ u in 𝓝 w, p u ∈ L.ctube) (u) :
    ∃ c : ℝ, 0 ≤ c ∧ L.FitsC (p u - p w) (c • im (p w)) := by
  have step (x) : ∀ᶠ t : ℝ in 𝓝[>] 0, L.Le (p.vec x) (t⁻¹ • im (p w)) := by
    have k : Tendsto (fun t : ℝ => w + ic ((-t) • x)) (𝓝[>] 0) (𝓝 w) := by
      apply tendsto_nhdsWithin_of_tendsto_nhds
      simpa using (show Continuous (fun t : ℝ => w + ic ((-t) • x)) by fun_prop).tendsto 0
    filter_upwards [k.eventually hp, self_mem_nhdsWithin] with t m (ht : 0 < t)
    apply Le.of_smul (a := t) _ ht
    simpa [p.move, p.lin_ic, mem_ctube, le_iff, sub_eq_add_neg, smul_inv_smul₀ ht.ne'] using m
  obtain ⟨t,(ht : 0 < t),a,b,c,d⟩ := (eventually_mem_nhdsWithin.and
    ((step (re (u-w))).and ((step (-(re (u-w)))).and
      ((step (im (u-w))).and (step (-(im (u-w)))))))).exists
  refine ⟨t⁻¹, by positivity, ?_⟩
  rw [← p.lin_sub, FitsC, p.re_lin, p.im_lin]
  rw [map_neg] at b d
  exact ⟨⟨a,b⟩,c,d⟩

variable [Price.InitialAPI] [Fintype σ] {g : σ → ℕ} {s : Stencil σ ι}
  {D : DGCat.{0}} [Stable D] {β : Type} [TopologicalSpace β]
  {v : β → σ → ℚ} {Γ : β → D.triCat ⥤ C.triCat} {V : (σ → ℂ) → Price D.triCat}
  {F : Strict (S.Rep C) D}
  (m : Trace.Reading v g Γ P.val V)
  (a : ∀ x, ∃ u, S.rank u = 1 ∧ S.label u = s.label (v x) ∧
    ∀ X, Nonempty ((Γ x).obj (F.obj X) ≅ (S.atPacket C u).obj X)) {w}
  (hw : w ∈ Probe.upper) (hs : ∀ᶠ u in 𝓝 w, s.route u ∈ S.cone.ctube)
include m a hw hs
open Probe

private theorem cost_fare :
    ∃ k, 0 ≤ k ∧ ∀ X,
      (V w).mass (F.obj X) ≤ k * ((S.venue P.val h).P.fare (s.route w) X).m := by
  have bench : (S.venue P.val h).P.Bench d := (r.priced P.property).bench
  have hz := hs.self_of_nhds
  obtain ⟨_, hb⟩ := S.cone.exists_qpos
  have cost (x) : ∃ k, ∀ X,
      P.val.mass ((Γ x).obj (F.obj X)) ≤
        k * ((S.venue P.val h).P.fare (s.route w) X).m := by
    obtain ⟨u,hu,l,i⟩ := a x
    obtain ⟨c,hc,f⟩ := fits_route _ hs (- rc (qr (v x)))
    rw [Stencil.route_label, ← l] at f
    refine ⟨Real.exp (6*d*(1+c)), fun X => ?_⟩
    rw [P.val.mass_iso (i X).some, ← Price.fare_m, (tap r P (h := h) hu hb).fare]
    exact bench.fare_cost hz (mem_real _ _) hc f X
  obtain ⟨t,k,hk,m⟩ := m.recover_mass hw
  choose c g' using cost
  obtain ⟨d',hd⟩ := ((t.finite_toSet.image c).insert 0).bddAbove
  have nn : 0 ≤ d' := hd (Set.mem_insert _ _)
  refine ⟨k*d', mul_nonneg hk.le nn, fun X => ?_⟩
  have f := (bench.fare_basic hz X).nonneg
  rw [mul_assoc]
  exact m _ _ (mul_nonneg nn f) (fun x hx => (g' x X).trans (mul_le_mul_of_nonneg_right
    (hd (Set.mem_insert_of_mem _ (Set.mem_image_of_mem c hx))) f))

private theorem cost_tilt {y} (hv : S.cone.Pos y) (c : ℝ) (hc : 0 < c) :
    ∃ k, 0 ≤ k ∧ ∀ τ : ℂ, 0 < τ.im → |τ.re| ≤ c * τ.im →
      ∀ X, (V w).mass (F.obj X) ≤
        k * ((S.venue P.val h).P.price (s.route w + τ • rc y)).mass X := by
  have bench : (S.venue P.val h).P.Bench d := (r.priced P.property).bench
  have hz := hs.self_of_nhds
  obtain ⟨b,hb,m⟩ := cost_fare r P (h := h) m a hw hs
  refine ⟨b * Real.exp (6*d*(1+(c+1))), by positivity, fun τ ht k X => ?_⟩
  have t := mem_tilt hz hv ht
  rw [← Price.fare_m, ← Price.fare_m, ← bench.fare_eq t, mul_assoc]
  refine (m X).trans (mul_le_mul_of_nonneg_left
    (bench.fare_cost (S.cone.tube_subset_ctube t) hz (by positivity) ?_ X) hb)
  have bound : ‖τ‖ ≤ (c+1)*τ.im := (Complex.norm_le_abs_re_add_abs_im τ).trans (by
    rw [abs_of_pos ht, add_mul, one_mul]
    gcongr)
  rw [map_add, im_smul, im_rc, re_rc, smul_zero, zero_add, sub_add_cancel_left]
  apply ((hv.nn.fits.rc_smul bound).neg).mono
  rw [mul_smul]
  exact Le.smul (by simpa [le_iff] using mem_ctube.mp hz) (by positivity)

private theorem input {b} (hb : S.cone.Pos (qr b)) {τ : ℂ} (ht : 0 < τ.im) :
    Trace.Input v Γ P.val
      (fun u => (S.venue P.val h).P.price (s.route u + τ • rc (qr b))) V
      F.enh (d * angle τ 0) (d * (1-angle τ 0)) g w := by
  have bch : (S.venue P.val h).P.Bench d := (r.priced P.property).bench
  have hz := hs.self_of_nhds
  let T u := s.route u + τ • rc (qr b)
  have real (u) (hu : im u = 0) : T u ∈ S.cone.tube :=
    mem_tilt (by rw [mem_ctube, Stencil.im_route, hu, map_zero]; exact S.cone.nn_zero) hb ht
  let z := T (-rc (spot w 0))
  have zt : z ∈ S.cone.tube := real _ (by simp)
  have zc := S.cone.tube_subset_ctube zt
  let y := im (s.route w)
  have yn : S.cone.NN y := hz
  have zy := (mem_tube.mp zt).add_nn yn
  have tr (t : ℂ) : s.route (traceAt w 0 t) + τ • rc (qr b) = z + t • rc y := by
    change s.route (-rc (spot w 0) + t • rc (im w)) + _ = _
    rw [Route.move, map_smul, Route.real, Stencil.route_vec, ← Stencil.im_route, add_right_comm]
  refine ⟨hw,(r.priced P.property).complete (mem_tilt hz hb ht),?_,m,?_,?_,?_,?_,?_⟩
  · simp_rw [tr]
    exact (bch.slice_poly zc yn zy).isPolyOn.holoOn
  · intro x
    exact (bch.cont.continuousAt (S.cone.open_tube.mem_nhds (real (rc x) (im_rc x)))).comp
      (show Continuous T from s.route.continuous.add continuous_const).continuousAt
  · refine ⟨4*d, fun t ht x => ?_⟩
    apply bch.disp
    · rw [tr]
      exact Chart.Bench.slice_mem zc yn zy ht
    · exact real _ (by ext; simp)
  · obtain ⟨c,hc⟩ := exists_gt (|τ.re| / τ.im)
    obtain ⟨k,-,m⟩ := cost_tilt r P (h := h) m a hw hs hb c (lt_of_le_of_lt (by positivity) hc)
    exact ⟨k,m τ ht ((div_lt_iff₀ ht).mp hc).le⟩
  · intro x p X f q hq
    obtain ⟨u,hu,l,i⟩ := a x
    change ((S.venue _ _).P.price (s.route (-rc (qr (v x))) + _)).Ge p X at f
    rw [Stencil.route_label, ← l] at f
    exact P.val.high_iso ((tap r P hu hb).ge ht f hq) (i X).some.symm
  · intro x p X f
    obtain ⟨u,hu,l,i⟩ := a x
    change ((S.venue _ _).P.price (s.route (-rc (qr (v x))) + _)).Low p X at f
    rw [Stencil.route_label, ← l] at f
    exact P.val.low_iso ((tap r P hu hb).low ht f) (i X).some.symm

public theorem fare [Price.RelationAPI] [TiltLaw] (X) :
    (V w).fare (F.obj X) = (S.venue P.val h).P.fare (s.route w) X := by
  have := r.finite
  obtain ⟨b,hb⟩ := S.cone.exists_qpos
  refine TiltLaw.fare (e := d) (b := qr b) (r.priced P.property).bench
    ⟨hs.self_of_nhds,hb,?_,?_,?_,cost_tilt r P m a hw hs hb⟩ X
  · intro X
    let q := S.euler P.val X
    let t := s.route.pull q
    obtain ⟨p,-,e,z⟩ := m.charge (F.obj X)
    suffices p = t by rw [z w hw,this,s.route.eval_pull]; rfl
    have eq : (fun y => p.eval (rc y)) = fun y => t.eval (rc y) := by
      refine m.dense.equalizer (p.continuous_eval.comp (by fun_prop))
        (t.continuous_eval.comp (by fun_prop)) (funext fun x => ?_)
      obtain ⟨u,h,l,i⟩ := a x
      change p.eval (rc (qr (v x))) = (s.route.pull q).eval (rc (qr (v x)))
      conv => lhs; rw [show rc (qr (v x)) = (fun i => (v x i : ℂ)) by ext; simp, ← e]
      rw [P.val.Z_iso (i X).some, (r.priced P.property).represents X u,h,l]
      simpa using (s.route.eval_pull (-rc (qr (v x))) q).symm
    exact (orthant σ).determining_qpos.ext (by rintro _ ⟨x,-,rfl⟩; exact congrFun eq _)
  · intro τ ht p X f q hq
    obtain ⟨send,-⟩ := (input r P (h := h) m a hw hs hb ht).send
    rw [Strict.enh_h] at send
    rw [← add_sub_cancel_right q ((d:ℝ)*angle τ 0)]
    exact send (f (by linarith))
  · intro τ ht p X f
    obtain ⟨-,send⟩ := (input r P (h := h) m a hw hs hb ht).send
    rw [Strict.enh_h] at send
    exact send f

omit r m a hw hs in
public theorem rf [Price.RelationAPI] [TiltLaw] : RFLaw where
  read {ι σ S d C} _ _ {g s α w} P h r a hw hs X := by
    let M := model g P
    exact fare (v := id) (g := g) r P
      ⟨continuous_real,dense_qr,fun _ => M.complete _,M.continuousOn,M.charge,
        M.recover_ge,M.recover_low,M.recover_mass⟩ (eval_iso a) hw hs X
  packet {ι S} _ _ _ {P} _ _ r p hu X := by
    obtain ⟨_,hb⟩ := S.cone.exists_qpos
    exact (tap r ⟨P,p⟩ hu hb).fare X

end OAI.NumberTheory.Langlands.LatticeModifications.Test.TariffProof
