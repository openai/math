module

public import OAI.NumberTheory.Langlands.Tits.TitsTangent
public import OAI.NumberTheory.Langlands.CAT0Sector
import OAI.NumberTheory.Langlands.Tits.Heating
import OAI.NumberTheory.Langlands.Tits.BusemannPairing
import OAI.NumberTheory.Langlands.ConeContraction
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp

/-!
# Successive heating

Paper 4 heat:two.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Tits
open _root_.Filter

variable {X : Type*} [MetricSpace X]

/-- No angle loss at o: the sector spanned by ξ, η at o is flat. -/
def BusFlat (ξ η : Tits X) (o : X) : Prop := ξ.tpair η o = pairing ξ η

def heatB (ξ η : Tits X) (x : X) : ℝ :=
  -η.busemann x (ξ.ray x 1) - pairing ξ η

def heatJ (ξ η : Tits X) (o x : X) : ℝ :=
  ξ.busemann o x + η.busemann o x - (coneAdd ξ η).busemann o x

variable [CAT0 X] {ξ η : Tits X} {o : X} {a b c d s t : ℝ}

lemma BusFlat.pair (h : BusFlat ξ η o) :
    pairing (ξ.tangent o) (η.tangent o) = pairing ξ η := by
  rwa [← tpair_eq]

lemma busFlat_iff :
    BusFlat ξ η o ↔ dist (ξ.tangent o) (η.tangent o) = dist ξ η := by
  rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, tangent_dist_sq, dist_sq_eq ξ η, BusFlat]
  constructor
  · intro h; rw [h]
  · intro h; linarith

lemma BusFlat.symm (h : BusFlat ξ η o) : BusFlat η ξ o := by
  rw [busFlat_iff, dist_comm, busFlat_iff.mp h, dist_comm]

lemma BusFlat.of_dist (h : ∀ t : ℝ, 0 ≤ t →
    dist (ξ.ray o t) (η.ray o t) = t * dist ξ η) :
    BusFlat ξ η o := by
  rw [busFlat_iff]
  refine tendsto_nhds_unique (tendsto_tangent_dist ..) (tendsto_const_nhds.congr' ?_)
  filter_upwards [CATangent.eventually_pos] with t ht
  rw [h _ ht.le]
  field_simp

lemma BusFlat.dist_ray_eq (h : BusFlat ξ η o) (ht : 0 ≤ t) :
    dist (ξ.ray o t) (η.ray o t) = t * dist ξ η := by
  refine le_antisymm (dist_ray_le _ _ _ ht) ?_
  rw [← busFlat_iff.mp h, ← dist_dilate _ _ ht, ← geoLog_ray _ _ ht, ← geoLog_ray _ _ ht]
  exact dist_geoLog_le ..

variable [CompleteSpace X]

lemma tangent_dilate (ξ : Tits X) (o : X) (a : ℝ) :
    (dilate a ξ).tangent o = dilate a (ξ.tangent o) :=
  (tangent_contraction o).map_dilate ..

lemma BusFlat.scale (h : BusFlat ξ η o) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    BusFlat (dilate a ξ) (dilate b η) o := by
  rw [BusFlat, tpair_eq, tangent_dilate, tangent_dilate,
    pairing_dilate _ _ ha, pairing_dilate_right _ _ hb,
    pairing_dilate _ _ ha, pairing_dilate_right _ _ hb, h.pair]

lemma BusFlat.tangent_sector (h : BusFlat ξ η o) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (sector ξ η a b).tangent o = sector (ξ.tangent o) (η.tangent o) a b := by
  unfold sector
  rw [← tangent_dilate, ← tangent_dilate]
  exact (tangent_contraction o).map_coneAdd_of_dist (busFlat_iff.mp (h.scale ha hb))

lemma BusFlat.sectors (h : BusFlat ξ η o)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    BusFlat (sector ξ η a b) (sector ξ η c d) o := by
  rw [busFlat_iff, h.tangent_sector ha hb, h.tangent_sector hc hd,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg,
    dist_sector_sq _ _ ha hb hc hd, dist_sector_sq _ _ ha hb hc hd,
    tangent_speed, tangent_speed, h.pair]

lemma BusFlat.ray_interp (h : BusFlat ξ η o) (hs : 0 ≤ s) (hs' : s ≤ 1) (ht : 0 ≤ t) :
    (interp ξ η s).ray o t = interp (ξ.ray o t) (η.ray o t) s := by
  apply eq_interp hs hs'
  · refine (dist_ray_le _ _ _ ht).trans ?_
    rw [dist_interp_left _ _ hs hs', h.dist_ray_eq ht, mul_left_comm]
  · refine (dist_ray_le _ _ _ ht).trans ?_
    rw [dist_interp_right _ _ hs hs', h.dist_ray_eq ht, mul_left_comm]

lemma BusFlat.busemann_interp (h : BusFlat ξ η o) (x : X) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    (interp ξ η s).busemann o x ≤
      (1-s)*ξ.busemann o x + s*η.busemann o x := by
  refine le_of_tendsto_of_tendsto (tendsto_Q ..)
    (((tendsto_Q ..).const_mul _).add ((tendsto_Q ..).const_mul _)) ?_
  filter_upwards [eventually_gt_atTop 0] with t ht
  unfold Q
  rw [h.ray_interp hs hs' ht.le, flatTriangle_zero _ _ _ hs hs',
    dist_comm x, dist_comm x, dist_comm x]
  field_simp
  have hh := dist_interp_sq_le (ξ.ray o t) (η.ray o t) x hs hs'
  rw [h.dist_ray_eq ht.le] at hh
  linear_combination hh

lemma BusFlat.busemann_coneAdd (h : BusFlat ξ η o) (x : X) :
    (coneAdd ξ η).busemann o x ≤ ξ.busemann o x + η.busemann o x := by
  rw [coneAdd, dilate_busemann _ _ _ (by norm_num)]
  linear_combination 2 * h.busemann_interp x (s := 1/2) (by norm_num) (by norm_num)

lemma BusFlat.busemann_sector (h : BusFlat ξ η o) (x : X) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (sector ξ η a b).busemann o x ≤ a * ξ.busemann o x + b * η.busemann o x := by
  rw [← dilate_busemann _ _ _ ha, ← dilate_busemann _ _ _ hb]
  exact (h.scale ha hb).busemann_coneAdd x

lemma BusFlat.heatJ_nonneg (h : BusFlat ξ η o) (x : X) : 0 ≤ heatJ ξ η o x :=
  sub_nonneg.mpr (h.busemann_coneAdd x)

lemma heatB_nonneg (ξ η : Tits X) (x : X) : 0 ≤ heatB ξ η x := by
  rw [heatB, pairing_comm]
  linear_combination η.busemann_ray_le ξ x zero_le_one

omit [CompleteSpace X] in
lemma heatB_le (ξ η : Tits X) (x : X) :
    heatB ξ η x ≤ η.tpair ξ x - pairing ξ η := by
  unfold heatB
  linear_combination η.tpair_hinge ξ x zero_le_one

lemma heat_successive (ξ η : Tits X) (x : X) :
    dist (η.ray (ξ.ray x 1) 1) ((coneAdd ξ η).ray x 1) ^ 2 ≤ 2 * heatB ξ η x := by
  let y := ξ.ray x 1
  let z := η.ray y 1
  let g := coneAdd ξ η
  rw [dist_comm]
  refine (g.dist_ray_sq_le x z zero_le_one).trans ?_
  have h1 := η.dist_ray_sq_le y x zero_le_one
  rw [dist_comm, show dist y x = _ from dist_ray_base _ _ zero_le_one, busemann_comm] at h1
  rw [← g.busemann_add x y, ← pairing_self]
  unfold heatB
  have h2 := pairing_coneAdd_ge ξ η ξ
  rw [pairing_self, pairing_comm η] at h2
  have h3 := pairing_coneAdd_ge ξ η η
  rw [pairing_self] at h3
  rw [show pairing g g = _ from pairing_coneAdd_self ξ η, pairing_self, pairing_self]
  dsimp only [g, z, y] at *
  linear_combination h1 + 2 * h2 + 2 * h3 +
    2 * (coneAdd ξ η).busemann_ray_le ξ x zero_le_one +
    2 * (coneAdd ξ η).busemann_ray_le η (ξ.ray x 1) zero_le_one

lemma BusFlat.busemann_sector_lower (h : BusFlat ξ η o) (x : X)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    a * ξ.busemann o x + b * η.busemann o x - heatJ ξ η o x ≤
      (sector ξ η a b).busemann o x := by
  have h' := (h.sectors ha hb (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')).busemann_coneAdd x
  rw [coneAdd_sector _ _ ha hb (sub_nonneg.mpr ha') (sub_nonneg.mpr hb'),
    add_sub_cancel, add_sub_cancel, sector, one_dilate, one_dilate] at h'
  unfold heatJ
  linear_combination h' + h.busemann_sector x (sub_nonneg.mpr ha') (sub_nonneg.mpr hb')

lemma BusFlat.heatB_bound (h : BusFlat ξ η o) (x : X)
    (ha : 0 ≤ a) (ha' : a ≤ 1) (hb : 0 ≤ b) (hb' : b ≤ 1) :
    b * heatB ξ η x ≤ heatJ ξ η o x +
      ((1-a)^2 * (dist ξ 0)^2 + b^2 * (dist η 0)^2 -
       2*(1-a)*b*pairing ξ η)/2 := by
  have h1 := (sector ξ η a b).ray_min x (ξ.ray x 1) zero_le_one
  rw [dist_comm x, dist_ray_base _ _ zero_le_one, ← pairing_self,
    pairing_sector_self _ _ ha hb, pairing_self, pairing_self, ← busemann_sub _ o] at h1
  have h2 := h.busemann_sector (ξ.ray x 1) ha hb
  rw [busemann_ray' _ _ _ zero_le_one, ← η.busemann_add o x] at h2
  unfold heatB
  linear_combination h1/2 + h2 + h.busemann_sector_lower x ha ha' hb hb'

lemma BusFlat.heatB_bound_min (h : BusFlat ξ η o) (x : X) (hs : 0 ≤ s) (hs' : s ≤ 1) :
    s * heatB ξ η x ≤ heatJ ξ η o x + s^2/2 * min (dist ξ η ^ 2) (dist η 0 ^ 2) := by
  rcases min_choice (dist ξ η ^ 2) (dist η 0 ^ 2) with e | e
  · rw [e, dist_sq_eq]
    linear_combination h.heatB_bound x (sub_nonneg.mpr hs') (sub_le_self 1 hs) hs hs'
  · rw [e]
    linear_combination h.heatB_bound x zero_le_one le_rfl hs hs'

end OAI.NumberTheory.Langlands.Tits
