module
public import OAI.NumberTheory.ShaFiniteness.Jets.Extras
public import OAI.NumberTheory.ShaFiniteness.Jets.Walk

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.Workshop
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {E : Geo} {u : Param} {M : Type} {D : ActData E u} {s : ℝ}
    (W : Workshop D s) (J : ArchKit D.arena)
    (l : Layout u M) (S : Switch D.arena M) {P : Pt}

@[internal] private def HTotal (B : LeafOp D s none) : Prop :=
  ★(∀ x y, B x y ≠ 0 → y.1.2.val + x.2.val ≤ x.1.2.val + y.2.val)

@[internal] private def spill (B : LeafOp D s none) : Prop :=
  ★[j := u.j D.n s none](∀ x y, B x y ≠ 0 → j + x.2.val ≤ x.1.2.val + y.2.val)

lemma fl_apply (x : D.S) : W.fl x = isnd (W.station none x) := by
  unfold fl
  standardize; rfl

lemma step_fek (hp : (S.fixture none).Site P) (a : Option (Arc E D.K)) :
    Step W J l S (W.term l S none P none) (W.term l S none P a) := by
  obtain ⟨c,h⟩ := Fixture.substitution _ hp a
  obtain ⟨B,b₁,b₂,b₃,b₄⟩ :
      ∃ B : LeafOp D s none, HTag B ((↑(u.j D.n s none + u.k D.n s) : ℝˢ) * std c) ∧
        sided B ∧ HTotal B ∧ spill (rawMat S none P a - B * rawMat S none P none) := by
    have hj := (W.js none).dyadic
    standardize with hj
    obtain ⟨B,htag,htot,herr⟩ := h _ hj _
    exact ⟨B,htag,fun x y k => (htot x y k).1,fun x y k => (htot x y k).2,herr⟩
  right
  refine ⟨mount D.script (W.both none) B, W.both_on .., mount_pure,
    b₁.rat (W.coarse none c) _, W.sided_tri none b₂, ?_, ?_⟩
  · intro x y g h
    have k := W.both_ne none h
    rw [fl_apply,fl_apply]
    standardize with b₃ k
    exact b₃ _ _ k
  · rw [← turn_raw, ← turn_raw, ← W.sided_turn l S none b₂, ← map_mul, ← map_sub]
    apply turn_overflow
    rw [raw_mount, raw_mount, ← map_mul, ← map_sub]
    intro x y g k
    have ne := W.both_ne none k
    rw [fl_apply]
    standardize with b₄ ne
    exact b₄ _ _ ne

variable (i : Fin u.cap)

@[internal] private def OM (c : ℝ) (B : LeafOp D s (some i)) : Prop :=
  ★[j := u.j D.n s (some i), k := u.k D.n s](Margin edge (((j+k:ℕ):ℝ) * c) B)

private lemma om_side {c B} (hb : OM (D := D) (s := s) i c B) :
    Side W (mount D.script (W.both (some i)) B) ∧
      W.turn l S (some i) (mount D.script (W.both (some i)) B) =
        mount D.script (W.both (some i)) B := by
  have hs : sided B := by
    standardize with hb; exact hb.shape
  have hp : Plain D.n (W.both (some i)) (mount D.script (W.both (some i)) B) := by
    refine mount_plain ?_ ?_ (W.coarse (some i) c)
    · standardize with hb; exact hb.tag
    · standardize with hb; exact hb.unit
  exact ⟨⟨⟨W.both_on ..,hp.pure,hp.rat,hp.unit⟩, W.sided_tri (some i) hs,
    fun _ _ _ h => Op.diag_inflate (W.orth_fl_both i) h⟩, W.sided_turn l S (some i) hs⟩

@[internal] private def OMat : LeafOp D s (some i) :=
  ★[j := u.j D.n s (some i), k := u.k D.n s](J.formal (u.lvl (some i)) j k)

variable (c : Caliber E u)

include W in
private lemma o_short (hp : (S.fixture (some i)).Site P) (a : Arc E D.K) :
    ∃ cost, ∃ L R : LeafOp D s (some i), OM i cost L ∧ OM i cost R ∧
      short u (rawMat S (some i) P (some a) -
        L * OMat (c.arch D.arena) i * R * rawMat S (some i) P none) := by
  obtain ⟨cost,h⟩ := Fixture.ordinary _ c hp (patchLength u) a
  refine ⟨cost,?_⟩
  have hj := (W.js (some i)).dyadic
  have hd := patchLength_dvd (W.js (some i)) u
  standardize with hj hd
  obtain ⟨L,R,hL,hR,hk⟩ := h _ hj hd _
  refine ⟨L,R,hL,hR,(Nat.mul_le_mul_right (patchLength u) hk).trans ?_⟩
  rw [mul_right_comm,mul_right_comm (_/_),Nat.div_mul_cancel hd,card_leaf]

lemma step_ord (hp : (S.fixture (some i)).Site P) (a : Arc E D.K) :
    Step W (c.arch D.arena) l S
      (W.term l S (some i) P none) (W.term l S (some i) P (some a)) := by
  obtain ⟨cost,L,R,hL,hR,h⟩ := o_short W S i c hp a
  obtain ⟨sl,tl⟩ := om_side W l S i hL
  obtain ⟨sr,tr⟩ := om_side W l S i hR
  left
  refine ⟨i,_,_,sl,sr,?_⟩
  rw [← tl, ← tr, ← W.turn_testO _ l S i, ← turn_raw, ← turn_raw, ← map_mul,
    ← map_mul, ← map_mul, ← map_sub]
  have rf := (W.frameO_valid (c.arch D.arena) i).good.rat
  have r := (W.raw_rat S (some i) hp (some a)).sub
    (((sl.rat.mul rf).mul sr.rat).mul (W.raw_rat S (some i) hp none))
  rw [show (W.frameO (c.arch D.arena) i).raw =
    mount D.script (W.both (some i)) (OMat (c.arch D.arena) i) by
      rw [mount_apply]; change Op.inflate _ (ArchKit.formalOp ..) = _
      refine congrArg (Op.inflate _) ?_
      standardize; rfl,
    raw_mount,raw_mount,← map_mul,← map_mul,← map_mul,← map_sub] at r ⊢
  exact W.turn_low l S (some i) h r

lemma step (i) (hp : (S.fixture i).Site P) (a) :
    Step W (c.arch D.arena) l S (W.term l S i P none) (W.term l S i P a) := by
  cases i with
  | none => exact W.step_fek _ l S hp a
  | some j =>
    cases a with
    | none => exact Step.refl
    | some a => exact W.step_ord l S j c hp a

end OAI.NumberTheory.ShaFiniteness.Jets.Workshop
