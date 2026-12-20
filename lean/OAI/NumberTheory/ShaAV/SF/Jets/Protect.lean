module

public import OAI.NumberTheory.ShaAV.SF.Jets.Drag

/-!
# Torsion endpoint at an ordinary station

On sufficiently many columns the centered transfer is supported
as for grid translation. Thus after twisting and compensating by a
gate shift we get the untwisted operator — not exactly, but upon
multiplication on the right by a projector of high rank.

Cf. the `drag_ord` lemma in `ShaFiniteness.Jets.Finish` (there for an
exact grid permutation).
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV

open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (F : Raw.Factory D.arena)
    (l : LayoutV u M) (S : SwitchV D.arena M) (i : Fin u.cap) (t : u.Γ)

def bare : D.script.R :=
  W.raw F (some i) (F.tor (some i) t) (F.quiet (some i))

private abbrev OOp (D : ActDataV u) (s : ℝ) (i : Fin u.cap) :=
  HMatrix (StationV u D.n s (some i)) (StationV u D.n s (some i)) D.K

@[internal] private def Cleared (E : OOp D s i) : Prop :=
  ★[B := shaft (s := s) F (some i) (F.tor (some i) t)](E.IsDiag ∧
    ∀ x y, (B * E) x y ≠ 0 → y.1.val = x.1.val + (D.arena.iso t).val)

variable {ε : ℝ}

include W in
private lemma cleared_exists (hε : 0 < ε) :
    ∃ E : OOp D s i, HTag E 0 ∧ short ε (1 - E) ∧ Cleared F i t E := by
  have hj := W.late (some i) ((F.table (some i)).endpoint rfl hε)
  standardize with hj
  obtain ⟨bad,hb,h⟩ := hj
  refine ⟨Matrix.diagonal (fun x => if x ∈ bad then 0 else 1), ?_, ?_,
    Matrix.isDiag_diagonal _,fun x y ne => ?_⟩
  · refine ⟨_,WFinite.zero,fun w => le_rfl,asum_zero.le,fun w x y => ?_⟩
    rw [Matrix.diagonal_apply]
    split_ifs <;> simp
  · rw [← Matrix.diagonal_one, Matrix.diagonal_sub, Matrix.rank_diagonal]
    convert hb using 2
    rw [← Fintype.card_coe]
    exact Fintype.card_congr (Equiv.subtypeEquivRight fun x => by by_cases hx : x ∈ bad <;> simp [hx])
  · rw [Matrix.mul_diagonal] at ne
    split at ne
    · exact (ne (mul_zero _)).elim
    exact h t x y ‹_› (left_ne_zero_of_mul ne)

lemma bare_plain : Plain D.n (W.station (some i)) (W.bare F i t) :=
  let h := F.site_t (some i) t
  ⟨W.raw_station F _ h, W.raw_pure .., W.raw_rat F _ h _, W.raw_unit F _ _ h⟩

lemma drag_rat (j : u.Index) : (W.drag F l S j t).Rat D.n :=
  (W.term_rat F l S j (F.site_t j t) _).mul (Op.rat_gate _)

lemma drag_on : OnPort (W.station (some i)) (W.drag F l S (some i) t) := by
  rw [drag,term,bend_inv]
  exact ((OnPort.mul ⟨_,rfl⟩ (W.bare_plain F i t).onPort).mul
    (W.bend_station ..)).mul (OnPort.gate _)

lemma drag_protected (hε : 0 < ε) :
    ∃ P : D.script.R, OnPort (W.station (some i)) P ∧ P.Pure ∧ P.Rat D.n ∧
      (1 - P).rank ≤ ε ∧
      W.drag F l S (some i) t * P = W.bare F i t * P := by
  obtain ⟨E,ht,hs,he⟩ := cleared_exists W F i t hε
  let P := mount D.script (W.station (some i)) E
  have pure : P.Pure := mount_pure
  refine ⟨P,mount_on,pure,ht.rat (by trop) _,?_,?_⟩
  · convert mount_rank (p := W.station (some i)) hs hε.le using 2
    rw [map_sub,map_one]
  have fix : W.turn l S (some i) P = P := by
    refine W.turn_fixed l S (some i) pure (fun _ _ _ ne => ?_)
    unfold P at ne
    rw [mount_coeff ne] at ne
    standardize with he ne
    exact congrArg Prod.fst (by_contra fun h => ne (he.1 h))
  let f := fun m => S.β (some i) m • t
  have twist :
      W.turn l S (some i) (W.bare F i t * P) = W.bare F i t * P * Op.gate (l.shift f) := by
    apply W.turn_shift l S (some i) ((W.bare_plain F i t).pure.mul pure)
    intro x y g ne
    unfold P bare at ne
    rw [W.raw_center F _ (F.site_t _ t), ← map_mul] at ne
    rw [mount_coeff ne] at ne
    standardize with he ne
    let k := GridV.inc (dim := u.dim) (u.lvl_dvd (some i))
    have e := he.2 _ _ ne
    replace e : k _ = k _ + D.arena.iso t := Subtype.ext e
    rw [SwitchV.gatesV,gatesV,gatesV,e, ← l.shift_add]
    refine congrArg _ (funext fun m => ?_)
    rw [map_add,AddEquiv.symm_apply_apply,smul_add]; rfl
  rw [map_mul,bare,turn_raw,fix] at twist
  rw [drag,(pure.commute _).symm.right_comm,twist,mul_assoc, ← Op.gate_mul,
    ← l.shift_add, show (fun m => -_) = -f from rfl,add_neg_cancel,l.shift_zero,Op.gate_one,mul_one]
  rfl

end OAI.NumberTheory.ShaFiniteness.Jets.WorkshopV
