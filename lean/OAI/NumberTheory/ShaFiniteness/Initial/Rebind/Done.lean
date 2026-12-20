module
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Bridge
public import OAI.NumberTheory.ShaFiniteness.Initial.Rebind.Twist

/-!
# Finalizing slot recoating
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness

open OAI.NumberTheory.RankCircuits Stage Stage.Obj Tower WC WC.Bundle Filter OAI.NumberTheory.HeckeWeil.AR
set_option synthInstance.maxSize 4096

open OAI.NumberTheory.RankCircuits.Square (Stamp)

variable {D : Script} {W : WC D.wt} [W.Sound] {s t : Stamp}

namespace Plate.Dress

variable {P : Plate D W s} {Q : Plate D W t} {f : P.obj ⟶ₒ Q.obj}
  (d : P.Dress Q f)

include d in
theorem col_act (σ) {T : D.Bop} (h : T.Rat) :
    (d.board.act T).comp (f.comp (P.pr {σ})) =
      (f.comp (P.pr {σ})).comp (P.act T) := by
  change (Q.act T).comp _ = _
  rw [← Obj.Hom.assoc, ← d.cloth.act h, Obj.Hom.assoc, Obj.Hom.assoc]
  exact congrArg f.comp (P.pr_commute _ h).symm.eq

theorem spec_sep {T : D.Bop} (h : T.Good) (w w' u) :
    (d.board.sep w).Spec (d.board.sep w') (Q.act T) u (Q.hot u T) :=
  ⟨d.board.sync h.rat w w' u, (d.cloth.tgt.sep_spec h w w' u).sends⟩

theorem olden : d.board.Olden := by
  refine ⟨d.cloth.tgt.rank_vert, ?_, d.cloth.tgt.enf_maps, d.cloth.tgt.base_maps⟩
  intro T h w w' hc
  have good := D.good_lift h
  refine (fee_modify_iff (A := d.board.can w) (B := d.board.can w') Q.enf Q.enf
    Q.enf_fin Q.enf_fin (fun u =>
      .inr ⟨_, ⟨d.board.sync good.rat w w' u, d.cloth.tgt.base_maps good.rat u
        (good.integralAt _) (D.blockConst_lift _ _)⟩, (d.spec_sep good w w' u).sends⟩)).mp ?_
  refine d.test (X := d.board.sep w') (fun u => ⟨_, d.spec_sep good w w' u⟩) (fun σ => ?_)
  rw [d.col_act σ good.rat]
  exact (d.column w' σ).comp (d.cloth.src.integral_sep h w w' hc)

theorem integral_pr (σ w) : (d.board.sep w).Integral (d.board.sep w) (Q.pr {σ}) := by
  refine d.test (fun u => ⟨_, d.spec_sep (D.good_proj _) w w u⟩) (fun τ => ?_)
  rw [← Obj.Hom.assoc, ← d.cloth.act (D.rat_proj _), Obj.Hom.assoc]
  change (P.sep w).Integral (d.board.sep w) (f.comp (P.pr {σ} * P.pr {τ}))
  by_cases e : σ = τ
  · rw [e, P.pr_sq]
    exact d.column w τ
  · rw [P.ortho.mul e]
    have : f.comp (0 : P.obj ⟶ₒ P.obj) = 0 := Obj.Hom.ext (fun _ => map_zero f)
    rw [this]
    exact integral_zero ..

theorem integral_twist (q x w) :
    (d.board.can w).Integral (d.board.tilt (w+x) (D.fiber q) x)
      (Q.vert (D.pow q x)) := by
  refine (d.olden.integral_twisted_iff q x w (w+x)).mp ?_
  refine d.test (fun u => ⟨_, d.olden.twisted_spec q x w (w+x) u⟩) (fun σ => ?_)
  rw [BAction.vert,d.col_act σ (D.rat_lift (D.rat_pow q x))]
  have i : P.Inter d.board (f.comp (P.pr {σ})) :=
    fun r y => (d.col_act σ (D.rat_lift (D.rat_pow r y))).symm
  exact (i.integral_twisted (d.column (w+x) σ) q x).comp
    ((d.cloth.src.integral_twisted_iff q x w (w+x)).mpr (P.integral_twist q x w))

theorem calibrated : d.board.Cal ⊤ :=
  ⟨d.board.stable_top, Q.calibrated.eq⟩

theorem mass_le (w w') :
    (d.board.can w).mass ≤ (d.board.can w').mass + (w-w') * Q.capacity := by
  let q : Nat.Primes := ⟨2,Nat.prime_two⟩
  let x := w'-w
  have h := (d.integral_twist q x w).map_inj (Q.vert_pow_bijective q x).1 ⊤
  rw [Obj.Hom.map_top, Obj.Hom.range_eq_top.mpr (Q.vert_pow_bijective q x).2,
      show w+x=w' from add_sub_cancel _ _,
      d.board.deg_tilt_stable _ _ _ d.calibrated.stable,
      deg_top, deg_top, ← WithBot.coe_add] at h
  simp only [d.calibrated.eq, ← Finset.sum_mul, D.sum_fiber_wt,
    one_mul,x,neg_sub,WithBot.coe_le_coe] at h
  exact h

theorem integral_id {w w'} (h : w ≤ w') :
    (d.board.can w).Integral (d.board.can w') Q.obj.id := by
  have k := d.olden.integral Op.good_one w w' (by simpa using h)
  rw [d.board.vert_one] at k
  exact k

@[implicit_reducible] def plate : Plate D W t where
  toBoard := d.board
  calibrated := d.calibrated
  fee_id w w' := by
    rcases le_total w w' with h | h
    · rw [max_eq_right (sub_nonpos.mpr h),zero_mul]
      exact d.integral_id h
    · rw [max_eq_left (sub_nonneg.mpr h)]
      refine (Bundle.Fee.inverse (d.integral_id h) (fun _ => rfl) (fun _ => rfl)).mono ?_
      rw [zero_add,sub_le_iff_le_add,add_comm _ (d.board.can w').mass]
      exact d.mass_le _ _
  fee_pow := d.olden.power
  pow_other := Q.pow_other
  le_enf := Q.le_enf
  ram := Q.ram

theorem full : d.plate.Full where
  rank_vert := d.olden.rank_vert
  integral := d.olden.integral
  integral_pr := d.integral_pr
  enf_maps := d.olden.enf_maps
  base_maps := d.olden.base_maps

end OAI.NumberTheory.ShaFiniteness.Plate.Dress
