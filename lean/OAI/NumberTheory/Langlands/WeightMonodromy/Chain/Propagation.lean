module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Chain.Stencil.Coverage

/-!
# Propagation through the multiplication chain

Paper 7 K2. Starting at either the interpolation or endpoint
profiles. At interpolation, pricing the discrepancy too gives
recovery of full-product pad bonus from chain readings: inside
the strip the discrepancy propagates, and off it the guard on
the full product already dominates the bonus.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Chain

open MeasureTheory Analysis.Langlands.Square MT Set

open Filter EN

variable {B : Bank} {p : ℕ} [Fact p.Prime] {O : Optic B p .zoom} {J : Job}

namespace Bench

variable (w : Bench O J) (M : Model B)
  [B.OK] [FiniteAPI B.geo] [TapAPI B]

omit [TapAPI B] in
lemma type_cone {a : Ω → w.A} {s} (hs : Sector J.face s) (ha : M.TypeOn s a) :
    M.TypeOn J.cone a :=
  ha.mono_ae hs.meas J.cone_sec.meas (Eventually.of_forall (fun _ h => hs.subset h))

lemma type_full (j) : M.TypeOn J.cone (w.full j) :=
  ((w.type_cone M J.anchor_sec (w.type_x M)).pair
    (w.type_cone M J.drive_sec (w.type_y M))
    J.cone_sec.region).map (fun z => z.1*z.2^j)

lemma type_diff {j} (hj : j ≤ J.m) : M.TypeOn J.cone (w.full j - w.link j) :=
  type_sub (w.type_full M j)
    (w.type_cone M (J.strip_sec hj) (w.type_link M hj)) J.cone_sec.region

end Bench


namespace Stencil

variable (P : Stencil J) {w : Bench O J} {M : Model B}
variable [FiniteAPI B.geo] [O.OK] [TapAPI B]

lemma propagate_z (h : w.ask M P.bend.zA P.bend.zB) : w.read M w.z P.bend.zout := by
  have y : w.Pays M w.y J.drive (P.pot J.τ 0 J.right 0) :=
    .of_read P.valid.zB h.2 (fun _ => P.supply_zB)
  have soundY := P.pot_sound J.τpos P.Mpos.le J.fit_right J.Hpos.le
  have q (j) (hj : j ≤ J.m) :
      w.Pays M (w.link j) (J.strip j) (P.pot J.τ 0 (J.node j) (-J.debit)) := by
    induction j with
    | zero =>
      rw [w.link_zero]
      exact .of_read P.valid.zA h.1 (fun _ => P.supply_zA)
    | succ j ih =>
      have hj' := Nat.le_of_succ_le hj
      rw [w.link_succ]
      refine Bench.Pays.frag ?_ (w.uses_tail j) (J.strip_sec hj).meas
      exact (ih hj').mul y (J.strip_sec hj') J.drive_sec (w.type_link M hj') (w.type_y M)
        (P.pot_sound J.τpos P.Mpos.le (J.fit_node hj') (debit_le J)) soundY
        (P.step J.τpos le_rfl (J.node_adds j) (add_zero _).symm _ _ _)
  have q := q J.m le_rfl
  rw [J.strip_last,J.node_last] at q
  exact q.receipt_read J.home_sec
    (P.pot_sound J.τpos P.Mpos.le J.fit_last (debit_le J))

variable {k d : ℝ}

omit [TapAPI B] in
lemma y_zero (hk : k ≤ P.M) (h : w.read M w.y P.bend.uB) :
    w.Pays M w.y J.drive (P.pot 1 k J.right 0) :=
  .of_read P.u_right h (fun _ => P.supply_u J.leaf_right hk)

omit [TapAPI B] [FiniteAPI B.geo] [O.OK] in
lemma read_out {v : ℝ} {x : Ω → w.A} (hk : 0 ≤ k)
    (h : w.Pays M x J.home (P.pot 1 k J.last v)) : w.read M x (P.out v) :=
  h (P.out_scoped v) (fun _ => P.supply_out hk)

variable [B.OK] [EmCore B.geo]

lemma propagate_full (hn : 0 ≤ k) (hk : k ≤ P.M) (hd : d ≤ J.chip)
    (ha : w.read M w.x P.bend.uA)
    (y : w.Pays M w.y J.drive (P.pot 1 k J.right d)) {j} (hj : j ≤ J.m) :
    w.Pays M (w.full j) J.cone (P.pot 1 k (J.node j) (j*d)) := by
  induction j with
  | zero =>
    rw [w.full_zero,Nat.cast_zero,zero_mul]
    apply Bench.Pays.splice J.cone_sec.meas J.anchor_sec.meas
    · exact .of_read P.u_left ha (fun _ hz => P.supply_u (s := J.left) J.leaf_left hk
        (by rwa [J.zone_left]))
    · refine Bench.Pays.restrict (s := J.anchorᶜ) ?_ (fun _ h => h.2)
      exact .clear (M.clear_leaf _ J.anchor_sec.meas _) J.anchor_sec.meas.compl

  | succ j ih =>
    rw [w.full_succ]
    have hj' := Nat.le_of_succ_le hj
    have limit : j*d ≤ J.H :=
      (mul_le_mul_of_nonneg_left hd (Nat.cast_nonneg j)).trans
        ((mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hj') J.chip_pos.le).trans
          (J.chip_total.trans_le J.bonus_le))
    exact (ih hj').mul y J.cone_sec J.drive_sec (w.type_full M j) (w.type_y M)
      (P.pot_sound zero_lt_one hk (J.fit_node hj') limit)
      (P.pot_sound zero_lt_one hk J.fit_right (hd.trans (J.chip_le.trans J.bonus_le)))
      (P.step zero_lt_one hn (J.node_adds j) (by simp [add_mul]) _ _ _)

lemma base_full (h : w.ask M P.bend.uA P.bend.uB) {j} (hj : j ≤ J.m) :
    w.Pays M (w.full j) J.cone (P.pot 1 P.M (J.node j) 0) := by
  have h := P.propagate_full P.Mpos.le le_rfl J.chip_pos.le h.1 (P.y_zero le_rfl h.2) hj
  rwa [mul_zero] at h

lemma discrepancy (h : w.ask M P.bend.uA P.bend.uB) {j} (hj : j ≤ J.m) :
    w.Pays M (w.full j - w.link j) (if j = J.m then J.strip j else J.cone)
      (P.pot 1 0 (J.node j) J.T) := by
  induction j with
  | zero =>
    rw [w.full_zero,w.link_zero,sub_self]
    exact .zero
  | succ j ih =>
    have jlt : j < J.m := hj
    have hs := J.strip_sec hj
    have c := M.clear_frag (w.uses_tail j) hs.meas
    have inside : w.Pays M (w.full (j+1) - w.link (j+1)) (J.strip (j+1))
        (P.pot 1 0 (J.node (j+1)) J.T) := by
      have a := ih jlt.le
      rw [ite_eq_right jlt.ne] at a
      rw [w.full_succ,w.link_succ,← sub_add_sub_cancel _ (w.link j * w.y),← sub_mul]
      refine Bench.Pays.add ?_ (.clear c.2 hs.meas)
      exact a.mul (P.y_zero P.Mpos.le h.2) J.cone_sec J.drive_sec
        (w.type_diff M jlt.le) (w.type_y M)
        (P.pot_sound zero_lt_one P.Mpos.le (J.fit_node jlt.le) J.bonus_le)
        (P.pot_sound zero_lt_one P.Mpos.le J.fit_right J.Hpos.le)
        (P.step zero_lt_one le_rfl (J.node_adds j) (add_zero _).symm _ _ _)

    split
    · exact inside
    rename_i jne
    apply Bench.Pays.splice J.cone_sec.meas hs.meas inside
    apply Bench.Pays.sub
    · exact (P.base_full h hj).mono sdiff_subset (fun _ ha r _ =>
        P.pot_outside (Nat.succ_pos j) (lt_of_le_of_ne hj jne) ha.1 ha.2 r)
    · rw [w.link_succ]
      exact Bench.Pays.restrict (.clear c.1 hs.meas.compl) (fun _ ha => ha.2)

theorem rules (w : Bench O J) : P.bend.Rules w where
  endpoint _ := P.propagate_z
  base _ h := by
    have a := P.base_full h le_rfl
    rw [J.node_last] at a
    exact P.read_out P.Mpos.le (a.restrict J.home_sec.subset)
  boost _ h := by
    have a := P.propagate_full le_rfl P.Mpos.le le_rfl h.1
      (.of_read (P.u_right.add J.boost_scoped) h.2 (fun _ => P.supply_vB)) le_rfl
    rw [J.node_last,J.chip_total] at a
    exact P.read_out le_rfl (a.restrict J.home_sec.subset)
  recover M h hz := by
    have a := P.discrepancy h le_rfl
    rw [ite_eq_left rfl,J.strip_last,J.node_last] at a
    change w.read M (w.full J.m) _
    rw [← sub_add_cancel (w.full J.m) (w.link J.m)]
    exact Model.Read.add (P.read_out le_rfl a)
      (Model.Read.mono hz (w.probe_mono P.valid.plus P.uout_scoped P.uout_plus))

end Stencil
end OAI.NumberTheory.Langlands.WeightMonodromy.Chain
