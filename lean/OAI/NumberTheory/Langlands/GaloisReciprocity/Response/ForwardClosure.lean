module

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.ForwardAPI
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Plane
import OAI.NumberTheory.Langlands.GaloisReciprocity.Response.Graph.ForwardTransfer
import OAI.Probability.Langlands.Cov.Dual
import OAI.NumberTheory.Langlands.CAT0BusemannCocycles
import OAI.NumberTheory.Langlands.CAT0ConeTranslation

/-!
# Twin tests and calibration

We complete the singleton response argument with two uses of the deficit test
(of `Tits.Deficit`). This closes all of
`Theory`. No further assumptions needed.
-/

open Filter Topology
open scoped InnerProductSpace
open OAI.Probability.Langlands.Cov

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Response

open Tits

variable {ι : Type} [Fintype ι] [DecidableEq ι] {X : Type} [MetricSpace X] {p : X}
  {b c : Bath ι p} {M : Type}
  [CAT0 X] [CompleteSpace X]

/-! ## Duplication

Rescale both independent wires, with fixed relative scale chosen to make the
twin graphs orthogonal on the auxiliary side. We get the duplication inequality
from below and tangent orthogonality in case of equality.
-/

namespace Graph

section Dup

variable [AddCommGroup M] [Module ℂ M] (g : Graph b M) (v : M)

theorem duplication (ht : (g.radial v).Trace) (w : Twins ι) :
    0 ≤ (g.radial v).same w.a w.s w.t ∧
      ((g.radial v).same w.a w.s w.t = 0 → (g.line v w.y).tpair (g.line v w.x) p = 0) := by
  have hi : Incident (g.line v w.y) (g.line v w.x) (g.twinPlane v w) := by
    apply incident_of_pairing
    rw [plane_sq, show (2 : ℝ) = 1 + 1 by norm_num]
    exact add_le_add (g.pair_leg v w _) (g.pair_leg v w _)
  obtain ⟨l, hl⟩ := w.exists_adjust
  obtain ⟨e, k, he, hz⟩ := unit_exp w.z w.hz
  have hx := w.atLeg_ne (w.s * Real.exp l)
  obtain ⟨d, _, hd, hd'⟩ := unit_exp _ hx
  obtain ⟨C, hC, hshrink⟩ := ht.shrink' (pow_pos (norm_pos_iff.mpr hx) 2)
  refine hi.test (K := 3) (g.line_dist0 v w.x_ne)
    (by rw [plane_sq, g.line_dist0 v w.y_ne]; norm_num) hC.le
    (ht.dup_limit w.a_pos hl w.s w.t) ?_
  filter_upwards [eventually_ge_atTop |l|, hshrink] with r hr hshr
  refine ⟨b.step w.f (r + l) e r 1, b.step w.f (r + l) e r (ax d (-1)),
    b.step w.f (r + l) e r (ax d 1), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (b.dist_step_le w.hf he _ _).trans
    rw [abs_of_nonneg ((abs_nonneg _).trans hr)]
    have hlr := abs_add_le r l
    rw [abs_of_nonneg ((abs_nonneg _).trans hr)] at hlr
    linarith only [hr, hlr]
  · rw [deficit, Twins.x, Twins.y, g.step_leg v w he hz, g.step_leg v w he hz, neg_sq]
    exact add_le_add le_rfl (sub_le_sub (add_comm ..).le (g.step_plane v w he hz r l))
  · rw [Bath.dist_step, dist_one_ax hd]; norm_num
  · rw [Bath.dist_step, dist_one_ax hd]; norm_num
  · rw [Bath.dist_step, dist_ax hd]; norm_num
  · rw [g.step_offset v w.x_ne, Twins.x, w.move_chain he (Real.exp_ne_zero k) hz,
      g.offset_shrink v hx hd hd']
    exact hshr
  · rw [g.step_offset v w.y_ne, Twins.y, w.move_chain he (Real.exp_ne_zero k) hz]
    refine le_of_eq (g.stroke_orth v
      (smul_ne_zero (Real.exp_ne_zero r) (w.atLeg_ne _)) hd ?_ _)
    rw [← Complex.coe_smul, inner_smul_right, orth_rescale hd' (w.ortho_adjust hl), mul_zero]

lemma dup_of_trace (hdim : 2 ≤ Fintype.card ι) (ht : (g.radial v).Trace) :
    (g.radial v).Dup := by
  intro a s t ha hst
  obtain ⟨w, rfl, rfl, rfl⟩ := Twins.exists_sizes hdim ha hst
  exact (g.duplication v ht w).1

lemma twin_orthogonal (hs : (g.radial v).Sharp) (w : Twins ι) :
    (g.line v w.x).tpair (g.line v w.y) p = 0 := by
  rw [tpair_comm]
  apply (g.duplication v hs.trace w).2
  have := w.a_pos
  rw [Profile.same, hs (by positivity), hs (by positivity), hs this]
  norm_num

theorem orthogonal_calibrated (h : g.Calibrated v) {x y : Vec ι}
    (hli : LinearIndependent ℂ ![x, y]) (ho : 1 + ⟪x, y⟫_ℂ = 0) :
    (g.line v x).tpair (g.line v y) p = 0 := by
  obtain ⟨w, rfl, rfl⟩ := Twins.exists_pair hli ho
  exact g.twin_orthogonal v (g.sharp_of_calibrated v w.hf h) w

lemma plane_pair (hs : (g.radial v).Sharp) (w : Twins ι) (τ : Tits X) :
    (g.line v w.x).tpair τ p + (g.line v w.y).tpair τ p ≤ (g.twinPlane v w).tpair τ p := by
  have h : (g.twinPlane v w).tangent p =
      coneAdd ((g.line v w.x).tangent p) ((g.line v w.y).tangent p) := by
    have hp (u) : 1 ≤ pairing ((g.twinPlane v w).tangent p)
        ((g.line v (w.atLeg u)).tangent p) := by
      rw [pairing_comm, ← tpair_eq]
      exact (g.pair_leg v w u).trans (pairing_le_tpair ..)
    have hxy := g.twin_orthogonal v hs w
    rw [tpair_eq] at hxy
    apply eq_coneAdd
    · rw [pairing_self, hxy, tangent_speed, g.line_dist0 v w.x_ne, add_zero, _root_.one_pow]
      exact hp _
    · rw [hxy, pairing_self, tangent_speed, g.line_dist0 v w.y_ne, zero_add, _root_.one_pow]
      exact hp _
    · rw [pairing_self, pairing_self, pairing_self, hxy, tangent_speed, tangent_speed,
        tangent_speed, g.line_dist0 v w.x_ne, g.line_dist0 v w.y_ne, plane_sq]
      norm_num
  rw [tpair_eq, tpair_eq, tpair_eq, h]
  exact pairing_coneAdd_ge ..

end Dup

/-! ## Complementation

Dual test by scaling only the pure noise wire. -/

variable [NormedAddCommGroup M] [InnerProductSpace ℂ M]
  {g : Graph b M} {h : Graph c M}

namespace Dual

variable (hd : g.Dual h)

include hd

omit [CAT0 X] [CompleteSpace X] in
lemma swap_graphs : h.Dual g where
  opp := {
    pt := by intro P; rw [hd.opp.pt, inv_inv]
    plus := by intro H; rw [hd.opp.plus, neg_neg]
  }
  pair := by
    intro m n u x hx v y hy ho
    rw [pairing_comm]
    refine hd.pair _ hy _ hx fun j i ↦ ?_
    have := congrArg (starRingEnd ℂ) (ho i j)
    rwa [map_add, map_zero, inner_conj_symm, inner_conj_symm] at this

omit [CAT0 X] [CompleteSpace X] in
lemma axial_opp (f : Vec ι) (r) : b.pt (ax f r) = c.pt (ax f (-r)) := by
  rw [hd.opp.pt, ax, ax, neg_smul, exp_neg, inv_inv]

omit [CAT0 X] [CompleteSpace X] in
lemma pair_cross_leg {v : M} (hv : ‖v‖ = 1) (w : Twins ι) :
    0 ≤ pairing (g.line v w.x) (h.line v w.y) := by
  apply hd.pair_line_pair _ _ w.x_ne w.y_ne
  rw [inner_self_eq_one_of_norm_eq_one hv]
  exact w.orth_xy

lemma opposite_plane (v : M) (w : Twins ι) (r) :
    (h.twinPlane v w).busemann p (b.pt (ax w.f r)) = -r := by
  rw [hd.axial_opp, plane_ax]

theorem complement {v : M} (hv : ‖v‖ = 1) (ht : (g.radial v).Trace) (w : Twins ι) :
    0 ≤ (g.radial v).mixed (h.radial v) w.a w.s w.t ∧
      ((g.radial v).mixed (h.radial v) w.a w.s w.t = 0 →
        (h.twinPlane v w).tpair (g.line v w.x) p = -1) := by
  have hi : Incident (h.twinPlane v w) (g.line v w.x) (h.line v w.y) := by
    apply incident_of_pairing
    rw [h.line_dist0 v w.y_ne, _root_.one_pow, pairing_comm]
    exact le_add_of_le_of_nonneg (h.pair_leg v w _) (hd.pair_cross_leg hv w)
  obtain ⟨C, hC, hshrink⟩ := ht.shrink w.a_pos.le w.s_sq_pos
  have hst : w.s * w.t = 1 + w.a := w.mul
  refine hi.test (K := 1) (g.line_dist0 v w.x_ne)
    (by rw [plane_sq, h.line_dist0 v w.y_ne]; norm_num) hC.le
    (ht.opp_limit (h.radial v) w.a_pos hst) ?_
  filter_upwards [eventually_ge_atTop 0, hshrink] with r hr hshr
  refine ⟨b.pt (ax w.f r), b.pt (ax w.f (r - 1)), b.pt (ax w.f (r + 1)),
    ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [dist_p_ax b w.hf, abs_of_nonneg hr, one_mul]
  · rw [deficit, Twins.x, Twins.y, hd.opposite_plane, g.leg_cost, hd.axial_opp, h.leg_cost,
      neg_sq]
  · rw [b.dist_pt, dist_ax w.hf, sub_sub_cancel, abs_one]
  · rw [dist_comm, b.dist_pt, dist_ax w.hf, add_sub_cancel_left, abs_one]
  · rw [dist_comm, b.dist_pt, dist_ax w.hf, show r + 1 - (r - 1) = 2 by ring]
    norm_num
  · have hb := busemann_add (g.line v w.x) p (b.pt (ax w.f r)) (b.pt (ax w.f (r - 1)))
    rw [Twins.x, leg_cost, leg_cost] at hb
    rw [Twins.x]
    unfold variance at *
    linarith only [hb, hshr]
  · have hb := busemann_add (h.twinPlane v w) p (b.pt (ax w.f r)) (b.pt (ax w.f (r + 1)))
    rw [hd.opposite_plane, hd.opposite_plane] at hb
    linarith only [hb]

lemma opp_trace (hdim : 2 ≤ Fintype.card ι) {v : M} (hv : ‖v‖ = 1)
    (ht : (g.radial v).Trace) : (g.radial v).Opp (h.radial v) := by
  intro a s t ha hst
  obtain ⟨w, rfl, rfl, rfl⟩ := Twins.exists_sizes hdim ha hst
  exact (hd.complement hv ht w).1

lemma sharp_dual (hdim : 2 ≤ Fintype.card ι) {v : M} (hv : ‖v‖ = 1)
    (ht : (g.radial v).Trace) (ht' : (h.radial v).Trace) : (g.radial v).Sharp :=
  Profile.calibrate ht ht' (g.dup_of_trace v hdim ht) (h.dup_of_trace v hdim ht')
    (hd.opp_trace hdim hv ht) (hd.swap_graphs.opp_trace hdim hv ht')

lemma oppose {v : M} (hv : ‖v‖ = 1) (hs : (g.radial v).Sharp) (hs' : (h.radial v).Sharp)
    (w : Twins ι) : (g.line v w.x).tpair (h.line v w.x) p = -1 := by
  apply le_antisymm
  · have ha := w.a_pos
    have hop := (hd.complement hv hs.trace w).2 (by
      rw [Profile.mixed, hs' ha, hs (by positivity), hs' (by positivity)]
      norm_num)
    have hy : 0 ≤ (h.line v w.y).tpair (g.line v w.x) p := by
      rw [tpair_comm]
      exact (hd.pair_cross_leg hv w).trans (pairing_le_tpair ..)
    rw [tpair_comm, ← hop]
    exact (le_add_of_nonneg_right hy).trans (h.plane_pair v hs' w _)
  · have hcs := abs_pairing_le ((g.line v w.x).tangent p) ((h.line v w.x).tangent p)
    rw [← tpair_eq, tangent_speed, tangent_speed, g.line_dist0 v w.x_ne,
      h.line_dist0 v w.x_ne, one_mul] at hcs
    exact (abs_le.mp hcs).1

end Dual

end Graph

/-- The abstract response and calibration theory. -/
public theorem theory : Theory where
  response_eq g v _ _ he he' := g.response_unit_eq v he he'
  tpair_cross g _ v _ hx y z hy := g.tpair_cross_zero v hx y z hy
  calibrated_of_tpair g v _ he h :=
    g.calibrated_of_sharp v (g.radial_sharp v he h)
  orthogonal g v h _ _ hli ho := g.orthogonal_calibrated v h hli ho
  transfer g _ v w i hdim hnest _ he h := g.transfer_response v w i hdim hnest he h
  calibrate := by
    intro ι _ _ X _ _ _ p b c M _ _ g h hd hdim v hv e he hg hh
    have ht := g.radial_trace v he hg
    have ht' := h.radial_trace v he hh
    have hs := hd.sharp_dual hdim hv ht ht'
    have hs' := hd.swap_graphs.sharp_dual hdim hv ht' ht
    refine ⟨g.calibrated_of_sharp v hs, h.calibrated_of_sharp v hs', ?_⟩
    intro x hx
    obtain ⟨w, rfl⟩ := Twins.exists_left hdim hx
    exact hd.oppose hv hs hs' w

end OAI.NumberTheory.Langlands.GaloisReciprocity.Response
