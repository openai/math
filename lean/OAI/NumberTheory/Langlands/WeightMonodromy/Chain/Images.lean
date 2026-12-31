module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Film
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Profiles
public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Bench.Board
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FrameOps
public import OAI.NumberTheory.Langlands.WeightMonodromy.MT.FiniteAPI
import OAI.NumberTheory.Langlands.Lipschitz

/-!
# Images at the stage
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open _root_.MeasureTheory Analysis.Langlands.Square MT Set
open Bose
open scoped RealInnerProductSpace

open Filter EN Thread

variable {J : Job} {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom}

-- As in `Thread.Plate.mask_of_valid`, for the band's actual endpoints.
lemma Bench.band_mask (w : Bench O J) {f}
    (h : Band J.bottom (4*J.Q) f) : MT.Mask (shadow f) w.band := by
  have hc : Continuous (shadow f) :=
    (h.pl.continuous.comp continuous_coord).div continuous_radius (fun z => (radius_pos z).ne')
  apply mask_of_memLp w.narrow
  · obtain ⟨C,hC⟩ := h.pl.exists_lipschitz
    apply memLp_top_of_bound hc.aestronglyMeasurable (C * 2)
    filter_upwards [D_coord_ae] with y hy
    rw [shadow,norm_div, Real.norm_of_nonneg (radius_pos y).le, div_le_iff₀ (radius_pos _),
      mul_assoc, ← hy]
    have h0 := hC.dist_le_mul (coord y) 0
    rw [h.at_zero,dist_zero_right,dist_zero_right] at h0
    exact h0.trans (mul_le_mul_of_nonneg_left (norm_le _) (by positivity))
  · exact Eventually.of_forall (fun y => div_nonneg (h.nonneg _) (radius_pos y).le)
  · filter_upwards [D_coord_ae] with y hy
    intro e
    have m := h.mem (coord y) ((h.nonneg _).lt_of_ne
      (fun k => e (by rw [shadow, ← k, zero_div])))
    rw [hy] at m
    have a := Real.log_le_log h.pos m.1.le
    have b := Real.log_le_log (radius_pos y) m.2.le
    rw [radius,Real.log_exp] at a b
    have wide := w.wide
    unfold Job.width at wide
    constructor
    · rw [Job.base]; linarith only [b]
    · linarith only [a,wide]

namespace Stencil

variable (P : Stencil J) (w : Bench O J) {R : ℝ} {s : Spot}

lemma padImage_ae : P.padImage =ᵐ[rays] P.bend.plus := by
  filter_upwards [ae_rays] with z hz
  change P.stagePad (coord z) / radius z = P.out J.T z
  by_cases h : z.1 ∈ J.home
  · have face := (J.home_sec.subset h).1
    rw [div_eq_iff (radius_pos z).ne', mul_comm, out, mul_receipt h, padFee,
      stagePad,Job.x,Job.w,coord,proj_smul,proj_smul,← face,proj_dir,proj_next_dir,mul_one]
  · have e : P.stagePad (coord z) = 0 := by
      by_contra k
      obtain ⟨a,_,_,b⟩ := P.pad_radius ((P.pad_band.nonneg _).lt_of_ne (Ne.symm k))
      rw [D_coord (arcOpen_subset_arc hz),J.x_coord_eq hz] at a
      rw [J.bearing_coord a] at b
      exact h b
    rw [e,zero_div,(P.out_scoped _).van h]

lemma probe_plus [O.OK] :
    w.probe P.padImage = w.probe P.bend.plus := by
  have gl := O.laws.glass_plain w.A
  have p := fit_mask (w.band_mask P.pad_band) w.narrow
  have b := w.fit P.valid.plus
  exact le_antisymm (gl.mono p b P.padImage_ae.le) (gl.mono b p P.padImage_ae.symm.le)

def hot (R s) := P.crestImage s + slab w.band (J.smoke R s)

lemma hot_mask (R) (hs : J.Fit s) : MT.Mask (P.hot w R s) w.band :=
  (w.band_mask (P.crest_band hs J.Hpos.le)).add
    (mask_slab w.narrow measurableSet_Icc (J.smoke_tap R s).reg
      (.of_forall (J.smoke_nonneg R s)))

lemma u_le (hs : J.Leaf s) {z} (hz : D (coord z) = radius z) :
    P.u s z ≤ P.crestImage s z := by
  have nn := P.crest_nn s 0 (coord z)
  rw [crestImage,shadow,le_div_iff₀' (radius_pos z)]
  by_cases h : z.1 ∈ J.zone s
  · rw [u,mul_receipt h,radial, Job.capR]
    apply indicator_apply_le' _ (fun _ => nn)
    intro r
    change radius z < _ at r
    rw [P.crest_at hs.toFit _ (hz.trans_le r.le), hz]
  · rw [(P.u_scoped hs).van h, mul_zero]; exact nn

lemma hot_upgrade [O.OK] (hs : J.Leaf s) (hR : 0 ≤ R) :
    w.probe (w.wrap (J.zone s) R (P.u s)) ≤ w.probe (P.hot w R s) := by
  apply (O.laws.glass_plain w.A).mono
    (fit_mask (w.mask_wrap hR hs.sec.meas (P.u_scoped hs)) w.narrow)
    (fit_mask (P.hot_mask w R hs.toFit) w.narrow)
  filter_upwards [ae_rays,D_coord_ae,
    slab_nonneg w.band (.of_forall (J.smoke_nonneg R s))] with z hz d nn
  refine max_le ((P.u_le hs d).trans (le_add_of_nonneg_right nn))
    (le_add_of_nonneg_of_le (div_nonneg (P.crest_nn ..) (radius_pos z).le) ?_)
  apply indicator_apply_le' _ (fun _ => nn)
  intro h
  rw [slab_of_mem _ h.2]
  exact J.rear_outside hR hs hz h.1

def pairHot (R : ℝ) : Em B.geo w.pair :=
  (w.probe (P.hot w R J.left)).pair (w.probe (P.hot w R J.right))

lemma improves_fresh {G : Geo finiteKit} [FiniteAPI G] {A : AL}
    {q r : Em G A} (hqr : q ≤ r) (hq : Em.c G A 0 ≤ q)
    (low : LowAll q.state 0) :
    Improves r.state q.state := by
  have seen := promote_sees r low id
  have a := fresh seen (hq.trans hqr) zero_le_one
  have b := promote_cost (Sees.self q) hq hqr zero_le_one
  change cost 1 _ ≤ cap 1 q + (cap 1 r - cap 1 q) at b
  have e : promote r q.state id = r.state := by
    apply dist_eq_zero.mp
    nlinarith
  rw [← e]
  exact promote_improves ..

lemma improves_hot [O.OK] [B.OK] [EmCore B.geo] [TapAPI B] [FiniteAPI B.geo]
    (hR : 0 ≤ R) :
    Improves (P.pairHot w R).state (w.warmState R P.bend.uA P.bend.uB) := by
  have l := P.hot_upgrade w J.leaf_left hR
  rw [J.zone_left] at l
  exact improves_fresh (Em.pair_mono l (P.hot_upgrade w J.leaf_right hR))
    (w.both_pos hR P.u_left P.u_right)
    (w.both_ready hR P.u_left P.u_right).low

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
