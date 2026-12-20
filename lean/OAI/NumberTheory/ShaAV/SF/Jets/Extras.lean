module

public import OAI.NumberTheory.ShaAV.SF.Jets.Turn
public import OAI.NumberTheory.ShaAV.SF.Jets.Compare
public import OAI.NumberTheory.ShaFiniteness.FS.RankOp

/- Modified from ShaFiniteness.Jets.Extras; see also credits in ShaFiniteness. -/

/-!
## Lifting auxiliary matrices from finite comparisons

The low rank survives passage to the full spectator.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.ShaFiniteness.Jets
open OAI.NumberTheory.RankCircuits EC NSA Pas Growth Classical

namespace WorkshopV
variable {u : ParamV} {M : Type} {D : ActDataV u} {s : ℝ}
    (W : WorkshopV D s) (l : LayoutV u M) (S : SwitchV D.arena M) (i : u.Index)

section
variable {A : Obj.{0}} [HIdx A] {p : HP D.S A} {B : HMatrix A A D.K}

@[internal] def short (ε : ℝ) {K : Type} [Field K] (B : HMatrix A A K) : Prop :=
  ★ᵢ[A]((B.rank : ℝ) ≤ ε * Fintype.card A)

lemma mount_rank {ε : ℝ} (h : short ε B) (hε : 0 ≤ ε) :
    (mount D.script p B).rank ≤ ε := by
  rw [mount_apply,Op.rank_inflate]
  refine ((Op.rank_hasSt _).le (HasSt.of_std _)).mpr (.of_le ?_)
  have e : (Op.ofMatrix B : Op A D.K Gate).matrix = B := Op.matrix_ofMatrix B
  standardize with h e
  rw [e,Nat.card_eq_fintype_card]
  by_cases hz : Fintype.card A = 0
  · simp [hz,hε]
  · exact (div_le_iff₀ (by positivity)).mpr h

lemma turn_low (h : short (tinyV u) B) (r : (mount D.script p B).Rat D.n) :
    Low D.n (tinyV u) (W.turn l S i (mount D.script p B)) :=
  ⟨_,_,_,(W.bend_inv_good l S i).rat,r,(W.bend_good l S i).rat,mount_pure,
    mount_rank h (by money only),rfl⟩

lemma mount_plain {a : ℝˢ} (h : HTag B a) (hu : ★ᵢ[A](IsUnit B)) (ha : a ≼ (D.n:ℝˢ)) :
    Plain D.n p (mount D.script p B) := by
  refine ⟨mount_on,mount_pure,h.rat ha p,?_⟩
  apply IsUnit.map
  rw [isUnit_iff_exists]
  standardize with hu
  exact isUnit_iff_exists.mp hu

end

lemma both_on (B) : OnPort W.port (mount D.script (W.both i) B) := by
  obtain ⟨p,hp⟩ := W.both_inside i
  rw [hp]
  exact OnPort.larger mount_on

lemma both_ne {B} {x y g} (h : (mount D.script (W.both i) B).coeff x y g ≠ 0) :
    B (ipair (W.station i x) (W.probe x)) (ipair (W.station i y) (W.probe y)) ≠ 0 := by
  rw [mount_coeff h,both_apply,both_apply] at h
  exact h

abbrev LeafOp (D : ActDataV u) (s : ℝ) (i : u.Index) :=
  HMatrix (WheelIdx D s i) (WheelIdx D s i) D.K

@[internal] def sided {i} (B : LeafOp D s i) : Prop :=
  ★(∀ x y, B x y ≠ 0 → Raw.Edge x y)

lemma sided_turn {B : LeafOp D s i} (hb : sided B) :
    W.turn l S i (mount D.script (W.both i) B) = mount D.script (W.both i) B := by
  refine W.turn_fixed l S i mount_pure (fun _ _ _ h => ?_)
  have k := W.both_ne i h
  standardize with hb k
  exact (hb _ _ k).1

lemma sided_tri {B : LeafOp D s i} (hb : sided B) :
    TriV W (mount D.script (W.both i) B) := by
  intro x y g h
  have k := W.both_ne i h
  standardize with hb k
  exact (hb _ _ k).2

end WorkshopV
end OAI.NumberTheory.ShaFiniteness.Jets
