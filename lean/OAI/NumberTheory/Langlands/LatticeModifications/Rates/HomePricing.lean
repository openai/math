module

public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Bond
public import OAI.NumberTheory.Langlands.LatticeModifications.Rates.Blackout

import OAI.NumberTheory.Langlands.Score.ScoreAffine

/-!
# Pricing from home and generic quotients

Native versions for a window in the kit's own wire. In particular,
price through any strict quotient by a velocity cut.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.Rates

open CategoryTheory.Langlands Geometry.Langlands

open scoped Ac
open EN Real

variable {K : LabelKit} {A : Lab K} {m : Micro}

variable [GenericKit.{0}] [VelocityKit.{0}]
  {C : Ac.{0}} [Abel C] [TauDepth C] [Measured C] [LengthComplete C]
  [LocalCore C] [SemTensor C] [TailTensor C] {F : RateAtlas K} {p : Nat.Primes}
  [BT.AptAPI.{0}] {q : Vocalist F p C}
  {D : FB C}

/-- Integrates on a different probe point, paying up to price c. -/
def Admits (q : Vocalist F p C) (f : Mor (q.rep.wire A) D) (z : State q.geo A) (c : ℝ) :=
  CForm.Integral (shift (q.vocal.draw z) (-c)).val (Finish.mk (LForm.base D)) ((gen C).map f)

omit [VelocityKit] [BT.AptAPI] in
theorem admits_origin (hq : q.Valid) (f : Mor (q.rep.wire A) D) :
    CForm.Integral (q.vocal.draw (A:=A) 0).val (Finish.mk (LForm.base D)) ((gen C).map f) := by
  rw [hq.vocal.cold]
  exact (CForm.integral_mk _ _ _).mpr (LForm.integral_gen _)

theorem admits_ray (hq : q.Valid) {f : Mor (q.rep.wire A) D} {y : Echo q.geo A} {d t : ℝ}
    (hk : (q.vox.score y).ge d ≤ ((gen C).map f).ker) (ht : 0 < t) :
    Admits q f (y.point t) (t*d) := by
  rw [Admits, ← y.dir_ray ht.le, ← CForm.integral_eshift (t*d),
    ← EBT.Cell.val_shift, shift_shift, neg_add_cancel, shift_zero, ← hq.vocal.advance]
  refine ((CForm.integral_eshift (t*d)).mpr (admits_origin hq f)).from_advance
    ((Score.gt_le_ge ..).trans ?_)
  rw [Score2.toScore_scale,Score.ge_scale _ ht,mul_div_cancel_left₀ _ ht.ne']
  exact hk

omit [VelocityKit] [BT.AptAPI] in
theorem till_freight (hq : q.Valid) (f : Mor (q.rep.wire A) D) (H : ℝ)
    (s : Sb (q.rep.fiber.wire A)) :
    (hq.till A).freight (Portrait.base D) (admits_origin hq f) H s =
      ((win H).map f).push (genRed H s) := by
  rw [Portrait.freight,hq.till_patch]
  have : (hq.till A).lift (Portrait.base D) (admits_origin hq f) = f := by
    rw [Portrait.lift_eq]
    exact (Mor.seq_aid _).trans (Mor.aid_seq _).symm
  rw [this]

variable [TangentAPI.{0,0}] [ResidueKit.{0}] {x : Echo q.geo A} {L : ℝ} {s : q.vox.cuts A}
  {z : State q.geo A} {f : Mor (q.rep.wire A) D}

theorem Bond.stamp (h : Bond q m x L s) (hq : q.Valid) {c l margin k : ℝ}
    (hz : Admits q f z c) (hk : 0 < k)
    (cost : l + c + margin ≤ x.due m 0 z) {H : ℝ} (hH : 0 ≤ H) :
    Sealed (((win H).map f).push (genRed H s)) l
      (toll (-workerClock m * L) margin (dist 0 z) k / k) := by
  let := hq.scalar
  rw [← till_freight hq, ← x.tax]
  refine (x.stake m L).sealed hq.studio (h.cut hq) _ _ _ hz hH hk ?_
  rw [x.stake_fee]
  linarith only [cost]

variable {B : ℝ} {a : Arcade m B}

theorem Bond.ship (h : Bond q m x L s) (hq : q.Valid) {c l R : ℝ}
    (hz : Admits q f z c)
    (hR : a.Range R) (short : √(workerClock m) * dist 0 z ≤ a.u * R)
    (cost : l + c + a.tick ≤ x.due m 0 z) {H : ℝ} (hH : 0 ≤ H) :
    Sealed (((win H).map f).push (genRed H s)) l (a.u * a.tip R * quota m L) :=
  (h.stamp hq hz (a.tilt_pos hR) cost hH).weaken le_rfl
    (a.bill_div hR dist_nonneg short)

section
omit [GenericKit] [VelocityKit] [BT.AptAPI] [TangentAPI] [ResidueKit]
  [LengthComplete C] [LocalCore C] [SemTensor C] [TailTensor C]

/-- Quotient reformulation. -/
theorem blackout_iff {X Y : C} {g : Mor X Y} (hg : g.Epic)
    (s : Sb X) (l ε : ℝ) :
    Blackout s g.ker l ε ↔ Sealed (g.push s) l ε := by
  rw [Blackout, ← g.pull_push, ← g.gap_gc,push_spend,Mor.push_top,hg.range,Sealed]

theorem Blackout.through {D : FB C} {H ε : ℝ} {s t : Sb (win H D)} (h : Blackout s t H ε) :
    gap s t ≤ ε := by
  simpa [Blackout,spend_killed (killed_win ..)] using h

end

omit [VelocityKit] [BT.AptAPI] [TangentAPI] [ResidueKit]
  [LocalCore C] [SemTensor C] [TailTensor C] in
lemma exists_strict (s : Sb (gen C D)) :
    ∃ (E : FB C) (g : Mor D E), g.StrictEpi ∧ ((gen C).map g).ker = s := by
  obtain ⟨_,_,_,_,h,rfl⟩ := gen_lift_cut s
  exact ⟨_,_,h.epi,h.gen.exact.range.symm⟩

theorem Bond.blackout_stamp (h : Bond q m x L s) (hq : q.Valid) {d l margin k t : ℝ}
    (y : Echo q.geo A) (ht : 0 < t) (hk : 0 < k)
    (cost : l + t*d + margin ≤ x.due m 0 (y.point t)) {H : ℝ} (hH : 0 ≤ H) :
    Blackout (genRed H s) (genRed H ((q.vox.score y).ge d)) l
      (toll (-workerClock m * L) margin (dist 0 (y.point t)) k / k) := by
  obtain ⟨_,g,hg,e⟩ := exists_strict ((q.vox.score y).ge d)
  rw [← e,genRed_ker hg,blackout_iff (hg _)]
  exact h.stamp hq (admits_ray hq e.ge ht) hk cost hH

theorem Bond.blackout (h : Bond q m x L s) (hq : q.Valid) {d l t R : ℝ}
    (y : Echo q.geo A) (ht : 0 < t)
    (hR : a.Range R) (short : √(workerClock m) * dist 0 (y.point t) ≤ a.u * R)
    (cost : l + t*d + a.tick ≤ x.due m 0 (y.point t)) {H : ℝ} (hH : 0 ≤ H) :
    Blackout (genRed H s) (genRed H ((q.vox.score y).ge d)) l (a.u * a.tip R * quota m L) :=
  (h.blackout_stamp hq y ht (a.tilt_pos hR) cost hH).trans
    (a.bill_div hR dist_nonneg short)

end OAI.NumberTheory.Langlands.LatticeModifications.Rates
