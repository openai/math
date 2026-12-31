module

public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.Window
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.PathUnit
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Place.BundleMove
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Form.FormMetric
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-! # Recovering the place from local degree -/

namespace OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
open scoped Ac
open Filter Topology

variable {R : Arith}

public theorem iso_torsion_of_epic {X Y : R.C} [IsTorsion X]
    {f : Mor X Y} (hf : f.Epic) (h : R.deg X ≤ R.deg Y) : f.IsIso := by
  rw [R.deg_exact ⟨f.ker.incl_monic, f.exact_ker, hf⟩, add_le_iff_nonpos_left] at h
  have z := R.deg_eq_zero.mp (h.antisymm (R.deg_nonneg _))
  exact (f.exact_ker.monic_iff.mpr (z.eq_from _)).isIso hf

namespace Place
variable {v w : R.Place} {u t : ℝ}

public theorem path_le_of_degree (hu : 0 ≤ u) (ht : 0 ≤ t)
    (h : v.weight * u ≤ R.deg (v.reduce 0 u (w.window 0 t))) :
    v.path u ≤ w.path t := by
  have he := w.windowProj_short ht
  obtain ⟨exact', epic⟩ := v.reduce_rightExact 0 u he.exact he.epic
  have iso := iso_torsion_of_epic epic (by
    simpa [v.deg_reduce, width, max_eq_left hu] using h)
  have zero := exact'.monic_iff.mp iso.monic
  have hz : (v.shift u).map (w.step 0 t) ≫ₐ v.proj 0 u (w.line t) = 0 := by
    rw [v.proj_nat, zero, Mor.seq_zero]
  let A := w.lineBundle 0
  let C := w.lineBundle t
  have he' := v.proj_short hu (w.line t)
  let f := he'.exact.lift he'.monic _ hz
  have hf : f ≫ₐ v.trans 0 u _ = _ := he'.exact.lift_seq he'.monic _ hz
  have hm : (A.shift v u).map (C.shift v 0) f = aid _ := by
    have hmap := (A.shift v u).map_seq (C.shift v 0) (C.shift v u) f (v.trans 0 u _)
    erw [v.map_trans hu, Mor.seq_aid, hf, v.map_shift_map] at hmap
    exact hmap.symm.trans (w.map_step ht)
  have hg : (A.shift v u).form ≤ (C.shift v 0).form :=
    (Form.le_iff ..).mpr ((Bundle.integral_form ..).mpr ⟨_, hm⟩)
  rw [Bundle.form_shift, Bundle.form_shift, form_lineBundle, form_lineBundle,
    w.path_zero, v.path_zero] at hg
  change v.path u + 0 ≤ 0 + w.path t at hg
  simpa using hg

public theorem eq_of_late (hw : v.weight = w.weight)
    (h : ∀ a b, 0 ≤ a → a < b → v.path a ≤ w.path b) : v = w := by
  have hpos (a) (ha : 0 ≤ a) : v.path a = w.path a := by
    rw [← edist_eq_zero, ← nonpos_iff_eq_zero]
    let c := fun b => ENNReal.ofReal (w.weight * b - w.weight * a)
    have hc : Tendsto c (𝓝[>] a) (𝓝 0) := by
      have hd : Continuous c := ENNReal.continuous_ofReal.comp (by fun_prop)
      simpa [ContinuousWithinAt, c] using hd.continuousWithinAt (x := a) (s := Set.Ioi a)
    refine ge_of_tendsto (x := 𝓝[>] a) (f := fun b => c b + c b) ?_ ?_
    · simpa using hc.add hc
    filter_upwards [self_mem_nhdsWithin] with b (hb : a < b)
    simpa only [Form.edist_of_le (h _ _ ha hb), Form.edist_of_le (w.path_mono hb.le),
      path_deg, hw] using edist_triangle_right (v.path a) (w.path a) (w.path b)
  have e : v.path = w.path := by
    funext x
    rcases le_total 0 x with hx | hx
    · exact hpos x hx
    · calc
        _ = v.path x + (w.path (-x) + w.path x) := by
          rw [← coe_pathAdd w, ← w.pathAdd.map_add, neg_add_cancel, map_zero, add_zero]
        _ = w.path x := by
          rw [← hpos _ (neg_nonneg.mpr hx), ← add_assoc,
            ← coe_pathAdd v, ← v.pathAdd.map_add, add_neg_cancel, map_zero, zero_add]
  cases v; cases w; congr

end Place

end OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith
