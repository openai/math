module

import OAI.NumberTheory.ShaFiniteness.Bundle.WC.PiOps
public import OAI.NumberTheory.ShaFiniteness.FS.Width
public import OAI.NumberTheory.ShaFiniteness.FS.Rank
public import OAI.NumberTheory.RankCircuits.Place.API

/-!
# Full-slot action
-/

@[expose] public section
noncomputable section
set_option autoImplicit false


namespace OAI.NumberTheory.RankCircuits.Square.Stamp

theorem ram_nonneg (s : Stamp) (D : OAI.NumberTheory.ShaFiniteness.Script) (q) : 0 ≤ s.ram D q := by
  unfold ram
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) s.t_pos.le) (diffLog_nonneg ..)) s.pos.le

theorem ram_eq_zero (s : Stamp) {D : OAI.NumberTheory.ShaFiniteness.Script} {q} (h : Unram D.K q) :
    s.ram D q = 0 := by simp [ram,h.diffLog_eq]

end OAI.NumberTheory.RankCircuits.Square.Stamp

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits OAI.NumberTheory.HeckeWeil.AR Tower WC
open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Plate

variable (P : Plate D W s)

theorem enf_eq {u : FinPlace D.K} (hu : Unram D.K u.1) : P.enf u = P.base u :=
  le_antisymm (by simpa [s.ram_eq_zero hu] using P.ram u) (P.le_enf u)

theorem fee_sep_id (w w') :
    (P.sep w).Fee (P.sep w') P.obj.id (max (w-w') 0 * P.capacity) := by
  unfold Board.sep
  rw [Bundle.fee_modify_iff]
  · exact P.fee_id ..
  · exact fun u => .inr ⟨_, ⟨P.sync_id u w w',fun _ h => h⟩, fun _ h => h⟩

namespace Full

variable {P} (H : P.Full)
include H

theorem sends_base_unram {T : D.Bop} (ht : T.Rat) {u : FinPlace D.K} (hu : Unram D.K u.1)
    (hi : T.IntegralAt u.2) :
    (P.hot u T).Sends (P.base u) (P.base u) := by
  rw [← P.enf_eq hu]
  exact H.enf_maps ht u hi


variable {u : FinPlace D.K}

theorem sends_enf_good {T : D.Bop} (ht : T.Good) (u) :
    (P.hot u T).Sends (P.enf u) (P.enf u) :=
  H.enf_maps ht.rat u (ht.integralAt _)

theorem sends_proj (A) (hu : Unram D.K u.1) :
    (P.hot u (D.proj A)).Sends (P.base u) (P.base u) := by
  rw [← P.enf_eq hu]
  exact H.sends_enf_good (D.good_proj A) u

theorem sends_shift_enf {T : D.Bop} (ht : T.Rat) {d} (hi : T.DivAt u.2 d) :
    (P.hot u T).Sends (P.enf u) (P.shift u d (P.enf u)) := by
  intro x hx
  rw [P.mem_shift, ← Hom.mul_apply, Board.power, ← P.hot_mul (D.rat_lift (D.rat_pow ..)) ht]
  exact H.enf_maps ((D.rat_lift (D.rat_pow ..)).mul ht) u hi hx

theorem sends_shift_base {T : D.Bop} (ht : T.Rat) {d} (hi : T.DivAt u.2 d)
    (hb : T.BlockConst u.2) :
    (P.hot u T).Sends (P.base u) (P.shift u d (P.base u)) := by
  intro x hx
  rw [P.mem_shift, ← Hom.mul_apply, Board.power, ← P.hot_mul (D.rat_lift (D.rat_pow ..)) ht]
  exact H.base_maps ((D.rat_lift (D.rat_pow ..)).mul ht) u hi
    (fun σ τ h => by simp only [Pi.mul_apply, Script.lift_apply,hb _ _ h]) hx


theorem sends_lo {T : D.Bop} (ht : T.Rat) {d} (hi : T.DivAt u.2 d) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d - s.ram D u.1)) := by
  have h : P.shift u d (P.enf u) ≤ (P.base u).down (s.lo u.1 d - s.ram D u.1) := by
    have k := (P.shift_mono u d (P.ram u)).trans (P.shift_lo u d)
    rw [P.shift_down] at k
    simpa [Lat.down_down,sub_eq_add_neg] using Lat.down_mono (-s.ram D u.1) k
  exact fun _ hx => h (H.sends_shift_enf ht hi (P.le_enf _ hx))

theorem sends_lo_unram {T : D.Bop} (ht : T.Rat) {d} (hu : Unram D.K u.1)
    (hi : T.DivAt u.2 d) :
    (P.hot u T).Sends (P.base u) ((P.base u).down (s.lo u.1 d)) := by
  simpa [s.ram_eq_zero hu] using H.sends_lo ht hi

theorem integral_sep_vert {T : D.R} (ht : T.Good D.n) {w w'} (hw : w + T.cost D.n ≤ w') :
    (P.sep w).Integral (P.sep w') (P.vert T) := by
  have h : (P.can w).Integral (P.can w') (P.vert T) := H.integral ht _ _ hw
  unfold Board.sep
  refine Bundle.Integral.modify (A := P.can w) (B := P.can w')
    P.enf P.enf P.enf_fin P.enf_fin h ?_
  intro u


  have s : (P.can w).Sync (P.can w') (P.vert T) u _ :=
    P.sync (D.rat_lift ht.rat) w w' u
  rw [s.hot]
  exact H.sends_enf_good (D.good_lift ht) u


theorem integral_sep {T : D.Bop} (ht : T.Good) {c} (hc : T.Costs c)
    {w w'} (hw : w + c ≤ w') :
    (P.sep w).Integral (P.sep w') (P.act T) := by
  rw [← D.sum_single T, P.act_sum _ (fun σ _ => D.rat_single σ (ht.rat σ))]
  refine Bundle.Integral.sum (A := P.sep w) (B := P.sep w') ?_
  intro σ _
  rw [P.act_single _ (ht.rat σ)]
  have h : (P.sep w').Integral (P.sep w') (P.pr {σ}) := H.integral_pr σ w'
  exact h.comp (H.integral_sep_vert (ht σ) ((add_le_add_right (hc σ) w).trans hw))

theorem fee_sep {T : D.Bop} (ht : T.Good) {c} (hc : T.Costs c) (w w') :
    (P.sep w).Fee (P.sep w') (P.act T) (max (w+c-w') 0 * P.capacity) :=
  (P.fee_sep_id (w+c) w').comp_integral (H.integral_sep ht hc le_rfl)


theorem fee_vert {T : D.R} (ht : T.Good D.n) (w w') :
    (P.can w).Fee (P.can w') (P.vert T) (max (w + T.cost D.n - w') 0 * P.capacity) :=
  (P.fee_id (w + T.cost D.n) w').comp_integral (H.integral ht w _ le_rfl)

private theorem rational_good {T : D.Bop} (ht : T.Good) (w w') :
    (P.can w).Rational (P.can w') (P.act T) := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun σ => (T σ).cost D.n)).bddAbove
  have hk : T.Costs c := fun σ => hc (Set.mem_range_self σ)
  exact (Bundle.rational_modify_iff (P.can w) (P.can w') (h := P.enf_fin) (i := P.enf_fin)).mp
    (H.fee_sep ht hk w w').rational

theorem rational {T : D.Bop} (ht : T.Rat) (w w') :
    (P.can w).Rational (P.can w') (P.act T) := by
  obtain ⟨x,hx,hg,h⟩ := Op.rat_common (s := Finset.univ) (fun σ _ => ht σ)
  have h' : (D.lift (Op.scalar x) * T).Good := fun σ => h σ (Finset.mem_univ _)
  have r := H.rational_good h' w w'
  have s := H.rational_good (D.good_lift hg) w' w'
  have l : P.vert (Op.scalar x⁻¹) * P.vert (Op.scalar x) = 1 := by
    rw [← P.vert_mul hg.rat.inv hg.rat, ← Op.scalar_mul, inv_mul_cancel₀ hx,
      Op.scalar_one, BAction.vert_one]


  have k : P.vert (Op.scalar x) * P.vert (Op.scalar x⁻¹) = 1 := by
    rw [← P.vert_mul hg.rat hg.rat.inv, ← Op.scalar_mul, mul_inv_cancel₀ hx,
      Op.scalar_one, BAction.vert_one]
  have v : (P.can w').Rational (P.can w') (P.vert (Op.scalar x⁻¹)) :=
    s.inverse (DFunLike.congr_fun l) (DFunLike.congr_fun k)
  rw [P.act_mul (D.rat_lift hg.rat) ht] at r
  have e : (P.can w).Rational (P.can w') (P.vert (Op.scalar x⁻¹) *
      (P.vert (Op.scalar x) * P.act T)) :=
    v.comp r
  rwa [← mul_assoc, l, one_mul] at e

theorem rational_sep {T : D.Bop} (ht : T.Rat) (w w') :
    (P.sep w).Rational (P.sep w') (P.act T) :=
  (Bundle.rational_modify_iff (P.can w) (P.can w') (h := P.enf_fin) (i := P.enf_fin)).mpr
    (H.rational ht w w')

theorem rational_pr (A) (w w') :
    (P.can w).Rational (P.can w') (P.pr A) :=
  H.rational (D.rat_proj A) w w'


theorem specRank : SpecRank D.n P.vert where
  add := P.vert_add
  mul := P.vert_mul
  one := P.vert_one
  range ht hp := H.rank_vert hp ht

theorem len_single {X} (hx : SpecAction.Stable D.n P.vert X) (σ)
    {T : D.R} (h : T.Rat D.n) (hp : T.Pure) :
    len ((P.act (D.single σ T)).map X) = len (P.branch σ X) * T.rank := by
  have k : SpecAction.Stable D.n P.vert (P.branch σ X) := by
    intro A ha hA
    rw [← P.branch_vert σ ha]
    exact P.branch_mono _ (hx ha hA)
  rw [P.branch_single σ h,P.branch_vert σ h,(H.specRank.len_map k h hp).1]

theorem rank_single (σ) {T : D.R} (h : T.Rat D.n) (hp : T.Pure) :
    len (P.act (D.single σ T)).range = len (P.branch σ ⊤) * T.rank :=
  H.len_single (fun _ _ _ => le_top) σ h hp

end Full

namespace Good
variable {P} {X : P.obj.Cut}

theorem map (hx : P.Good X) (H : P.Full) {T : D.Bop} (h : T.Rat) :
    P.Good ((P.act T).map X) :=
  (H.rational h 0 0).map hx

theorem comap (hx : P.Good X) (H : P.Full) {T : D.Bop} (h : T.Rat) :
    P.Good ((P.act T).comap X) :=
  (H.rational h 0 0).comap hx

theorem branch (hx : P.Good X) (H : P.Full) (σ) : P.Good (P.branch σ X) :=
  hx.map H (D.rat_proj _)

end Good
end Plate
end OAI.NumberTheory.ShaFiniteness
