module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Stamp
public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed.Woven

/-!
# Basic stamping consequences
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed

open scoped Ac
open ArithmeticIntersections FundamentalCurve

variable {B : Base} [B.R.NeutralTensor] {T : Tower B} {A : T.Atlas}
  [A.Valid] (r : Reed A) {X : B.R.N}

open Filter
open scoped Topology

variable [r.Stamped] {x y : r.Pan X}

theorem stamp_mono (w : NNReal) (hx : r.Woven x) (hy : r.Woven y) (h : x ≤ y) :
    r.stamp w x ≤ r.stamp w y :=
  gap_nonpos.mp ((r.stamped.gap_le w hx hy).trans (gap_nonpos.mpr h))

theorem dist_stamp_le (w : NNReal) (hx : r.Woven x) (hy : r.Woven y) :
    dist (r.stamp w x) (r.stamp w y) ≤ dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist]
  exact add_le_add (r.stamped.gap_le w hx hy) (r.stamped.gap_le w hy hx)

theorem tendsto_stamp (w : NNReal) {ι : Type*} {l : Filter ι} [l.NeBot]
    {f : ι → r.Pan X} (hf : Tendsto f l (𝓝 x)) (h : ∀ᶠ i in l, r.Woven (f i)) :
    Tendsto (fun i => r.stamp w (f i)) l (𝓝 (r.stamp w x)) := by
  have hx := r.isClosed_woven.mem_of_tendsto hf h
  rw [tendsto_iff_dist_tendsto_zero] at hf ⊢
  exact squeeze_zero' (.of_forall fun _ => dist_nonneg)
    (h.mono fun _ hi => r.dist_stamp_le _ hi hx) hf

variable {p : Profile T.K} {w : NNReal}

theorem gap_stamp (h : p.mass ≤ w) (hx : r.Fits p x) (hy : r.Fits p y) :
    gap (r.stamp w x) (r.stamp w y) = gap x y := by
  rw [gap, ← r.stamped.inf _ hx.woven hy.woven, r.stamped.rank h hx,
    r.stamped.rank h (hx.inf hy), gap]
  simp only [Arith.Bundle.Panel.colen]
  ring

theorem dist_stamp (h : p.mass ≤ w) (hx : r.Fits p x) (hy : r.Fits p y) :
    dist (r.stamp w x) (r.stamp w y) = dist x y := by
  rw [dist_eq_rdist, dist_eq_rdist, rdist, r.gap_stamp h hx hy, r.gap_stamp h hy hx, rdist]

theorem stamp_sup (h : p.mass ≤ w) (hx : r.Fits p x) (hy : r.Fits p y) :
    r.stamp w (x ⊔ y) = r.stamp w x ⊔ r.stamp w y := by
  symm
  have hs := hx.sup hy.woven
  apply eq_of_le_of_rk_ge (sup_le (r.stamp_mono w hx.woven hs.woven le_sup_left)
    (r.stamp_mono w hy.woven hs.woven le_sup_right))
  have e := r.gap_stamp h hx hy
  rw [gap_eq, gap_eq, r.stamped.rank h hy] at e
  rw [r.stamped.rank h hs]
  unfold Arith.Bundle.Panel.colen at *
  linarith only [e]

variable [r.M.R.IsDense] [r.M.R.FormComplete]

theorem stamp_widen (h : p.mass ≤ w) (hx : r.Fits p x) (d : (duo T).pred X) :
    r.stamp w (x.widen (r.M.cut d)) = r.image w p d ⊔ r.stamp w x := by
  rw [hx.widen_eq, r.stamp_sup h (r.fits_red ..) hx, r.stamped.red h]

theorem cost_image (h : p.mass ≤ w) (hx : r.Fits p x) (d : (duo T).pred X) :
    x.cost (r.M.cut d) = gap (r.image w p d) (r.stamp w x) := by
  rw [← r.stamped.red h, r.gap_stamp h (r.fits_red ..) hx]
  exact (r.L.bound_slot _ _).cost_eq hx.le _

theorem stamp_pan (s : Motif T X) (h : s.extent.mass ≤ w) :
    r.stamp w (r.pan s) = r.pattern w s := by
  induction s with
  | red q d => exact r.stamped.red h d
  | join s t i j =>
    rw [Stencil.extent] at h
    rw [pan_join, r.stamp_sup h ((r.fits_pan s).mono le_sup_left)
      ((r.fits_pan t).mono le_sup_right),
      i ((Profile.mass_le_mass le_sup_left).trans h),
      j ((Profile.mass_le_mass le_sup_right).trans h)]
    rfl
  | meet s t i j =>
    rw [Stencil.extent] at h
    rw [pan_meet, r.stamped.inf _ (r.woven_pan s) (r.woven_pan t),
      i ((Profile.mass_le_mass le_sup_left).trans h),
      j ((Profile.mass_le_mass le_sup_right).trans h)]
    rfl

theorem eventually_stamp_pan (s : Motif T X) :
    ∀ᶠ w : NNReal in atTop, r.stamp w (r.pan s) = r.pattern w s := by
  filter_upwards [eventually_ge_atTop s.extent.mass.toNNReal] with w h
  exact r.stamp_pan s (Real.toNNReal_le_iff_le_coe.mp h)

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fabric.Reed
