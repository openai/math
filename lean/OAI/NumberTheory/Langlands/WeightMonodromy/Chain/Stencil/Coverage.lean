module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Profiles

/-!
# Coverage inequalities

Barrier envelopes at inputs and output, and off-strip guard slack.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

namespace Stencil

variable {J : Job} (P : Stencil J)

variable {p : ℝ} {s : Spot} {z : Xi}

lemma supply_u (hs : J.Leaf s) (hp : p ≤ P.M) (hz : z.1 ∈ J.zone s) :
    P.pot 1 p s 0 (z.1,radius z) ≤ radius z * P.u s z := by
  apply P.pot_le zero_lt_one (mul_nonneg (radius_pos z).le ((P.u_scoped hs).nonneg z))
  intro hr i
  rw [one_mul,offer,zero_mul,add_zero,P.u_at hz hr]
  exact (P.bar_le_ray hs.toFit hp (abs_le.mpr (hs.sec.subset hz).2)
    (J.t.mem_zone.mp hz).2 (by simpa using (radius_pos z).le) i).trans
    (P.G_zero_ray ..)

lemma supply_zB (hz : z.1 ∈ J.drive) :
    P.pot J.τ 0 J.right 0 (z.1,radius z) ≤ radius z * P.bend.zB z := by
  apply P.pot_le J.τpos (mul_nonneg (radius_pos z).le (P.valid.zB.nonneg z))
  intro hr i
  have c : P.u J.right z = J.τ * P.bend.zB z := congrFun P.valid.chordB z
  change z.1 ∈ J.zone J.right at hz
  rw [mul_left_comm,← c,P.u_at hz hr,offer,bar_zero,zero_mul,add_zero]
  exact (P.line_ray ..).trans (P.G_zero_ray ..)


lemma debit_guard (i : P.points) (z : Xi) :
    P.line J.left i (radius z) - J.debit*i.val + radius z * J.initial z ≤
      P.ray J.left i (radius z) := by
  have h := P.line_ray J.left i (radius z)
  have nn := mul_nonneg J.debit_nonneg (P.pos i).le
  by_cases hz : J.initial z = 0
  · rw [hz,mul_zero,add_zero]
    exact (sub_le_self _ nn).trans h
  obtain ⟨e,_,_,b⟩ := initial_prior hz
  by_cases n : P.Near J.left i (radius z)
  · rw [e]
    linarith only [n.debit,h]
  linarith only [P.ray_high J.fit_left i n,b,nn]

lemma supply_zA (hz : z.1 ∈ J.anchor) :
    P.pot J.τ 0 J.left (-J.debit) (z.1,radius z) ≤ radius z * P.bend.zA z := by
  apply P.pot_le J.τpos (mul_nonneg (radius_pos z).le (P.valid.zA.nonneg z))
  intro hr i
  rw [offer, bar_zero]
  rw [← J.zone_left] at hz
  have haveG := P.u_at hz hr
  have c : P.u J.left z = (1-J.τ) * J.initial z + J.τ * P.bend.zA z :=
    congrFun P.valid.chordA z
  rw [c] at haveG
  have a := mul_nonneg (mul_nonneg (radius_pos z).le J.τpos.le) (J.initial_scoped.nonneg z)
  linarith only [a, haveG, P.debit_guard i z, P.G_zero_ray J.left (radius z) i]

lemma supply_vB (hz : z.1 ∈ J.drive) :
    P.pot 1 0 J.right J.chip (z.1,radius z) ≤ radius z * P.bend.vB z := by
  change _ ≤ _ * (P.u J.right z + J.boost z)
  have nn := mul_nonneg (radius_pos z).le (J.boost_scoped.nonneg z)
  rw [mul_add]
  apply P.pot_le zero_lt_one (add_nonneg (mul_nonneg (radius_pos z).le
    (P.u_right.nonneg z)) nn)
  intro hr i
  rw [one_mul,P.u_at (show z.1 ∈ J.zone J.right from hz) hr,offer,bar_zero]
  apply le_trans _ (add_le_add (P.G_zero_ray _ _ i) le_rfl)
  by_cases n : P.Near J.right i (radius z)
  · have mem : z ∈ J.drive ×ˢ J.band J.β := ⟨hz,n.band⟩
    rw [Job.boost,Job.boxB,rect,indicator_of_mem mem,mul_comm _ J.b]
    exact add_le_add (P.line_ray ..) n.chip
  have fee := P.charge i (J.chip_le.trans J.bonus_le)
  exact (add_le_add le_rfl fee).trans ((P.ray_high J.fit_right i n).trans
    (le_add_of_nonneg_right nn))

lemma supply_out (hp : 0 ≤ p) {v} (h : P.out v z ≠ 0) :
    radius z * P.out v z ≤ P.pot 1 p J.last v (z.1,radius z) := by
  obtain ⟨i,_,a,_,hr⟩ := P.out_pick h
  have b := P.offer_le zero_lt_one hr p J.last v i z.1
  rw [one_mul] at b
  exact ((a.trans (add_le_add (P.line_bar _ _ _ _ _ _ _ hp) le_rfl))).trans b

lemma uout_scoped : Scoped J J.home P.bend.uout :=
  (J.demand_scoped.smul (sub_nonneg.mpr J.τle)).add (P.valid.zout.smul J.τpos.le)

lemma uout_plus : P.bend.plus ≤ P.bend.uout := by
  intro z
  change P.out J.T z ≤ (1-J.τ) * J.demand z + J.τ * P.bend.zout z
  by_cases h : P.out J.T z = 0
  · rw [h]
    exact P.uout_scoped.nonneg z
  obtain ⟨i,n,a,b,hr⟩ := P.out_pick h
  have c : radius z * P.bend.zout z = P.pot J.τ 0 J.last (-J.debit) (z.1,radius z) :=
    mul_receipt (e := P.pot J.τ 0 J.last (-J.debit)) b.1
  have d := P.offer_le J.τpos hr 0 J.last (-J.debit) i z.1
  rw [offer,bar_zero,← c] at d
  apply le_of_mul_le_mul_left _ (radius_pos z)
  rw [Job.demand,rect,indicator_of_mem b]
  linarith only [a,d,n.debit_end]

lemma guard_outside {j : ℕ} (j0 : 0 < j) (hj : j < J.m)
    {a : Angle} (ha : a ∈ J.cone) (hout : a ∉ J.strip j) (r : ℝ) (i) :
    P.line (J.node j) i r + J.E ≤ P.bar J.angle P.M (J.node j) i r (r*a.2) 0 := by
  have hs := J.fit_node hj.le
  apply P.bar_high hs
  apply le_trans (half_le_self (mul_nonneg hs.pos.le P.dpos.le))

  apply le_of_not_gt
  intro h
  have g := guard_angle hs ⟨J.angle_pos.le,J.angle_le⟩ h.le
  apply hout
  apply J.t.mem_zone.mpr
  refine ⟨ha.1, g.trans ?_⟩
  rw [breadth, ite_eq_right (by omega)]
  change _ ≤ 2*J.angle
  linarith only [P.dangle,J.γ_pos]

lemma pot_outside {j : ℕ} (j0 : 0 < j) (hj : j < J.m)
    {a : Angle} (ha : a ∈ J.cone) (hout : a ∉ J.strip j) (r : ℝ) :
    P.pot 1 0 (J.node j) J.T (a,r) ≤ P.pot 1 P.M (J.node j) 0 (a,r) := by
  apply P.pot_le zero_lt_one (P.pot_nn zero_lt_one ..)
  intro hr i
  apply le_trans _ (P.offer_le zero_lt_one hr P.M (J.node j) 0 i a)
  rw [offer,offer,zero_mul,add_zero,bar_zero]
  exact (add_le_add le_rfl (P.charge i J.bonus_le)).trans
    (P.guard_outside j0 hj ha hout r i)

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
