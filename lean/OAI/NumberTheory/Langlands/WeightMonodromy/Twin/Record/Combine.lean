module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Cross
import OAI.NumberTheory.Langlands.SessionTurn
import OAI.NumberTheory.Langlands.CAT0Sector

/-! Both registers. -/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.WeightMonodromy.Twin
namespace Record

open Geometry.Langlands
open _root_.NumberField Panel _root_.Filter

variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] {A : ArrayPair F E} (R : Record A)

def pre (o : Cut) (i) := (R.tile o i).pre Unit A.I

def put (b : Bool) (z : ∀ i, BookPoint (A.Box (R.n i))) (i) :=
  ((R.reg b).e i).put (z i)

def Leaf (b : Bool) (x : R.S.Flag) : Prop :=
  ∃ z, R.S.Mild (R.put b z) ∧ x = R.S.book (R.put b z)

lemma mild_L (o b) : R.S.Mild (R.put b fun i => (R.pre o i).point) :=
  (R.reg b).mild_point
lemma mild_J (o b) : R.S.Mild (R.put b fun i => (R.pre o i).negPoint) :=
  (R.reg b).mild_negPoint

lemma leaf_L (o b) : R.Leaf b (R.L o b) := ⟨_, R.mild_L o b, rfl⟩
lemma leaf_J (o b) : R.Leaf b (R.J o b) := ⟨_, R.mild_J o b, rfl⟩
lemma leaf_full (b) : R.Leaf b (R.reg b).full := ⟨fun _ => .const 1, (R.reg b).mild_full, rfl⟩
lemma leaf_neg (b) : R.Leaf b (R.reg b).neg := ⟨fun _ => .const (-1), (R.reg b).mild_neg, rfl⟩

lemma orth {b d} (h : b ≠ d) (i) (Q : R.S.C i) (z w) :
    let B := (R.S.P i).book Q
    pairing (B (((R.reg b).e i).put z)) (B (((R.reg d).e i).put w)) = 0 := by
  intro B
  cases b <;> cases d
  · contradiction
  · exact B.pairing_put_left_right (R.all.e i) z w
  · rw [pairing_comm]; exact B.pairing_put_left_right (R.all.e i) w z
  · contradiction

variable [Session.API]

lemma pair_leaf {b d x y} (h : b ≠ d) (hx : R.Leaf b x) (hy : R.Leaf d y) :
    0 ≤ pairing x y := by
  obtain ⟨z,hz,rfl⟩ := hx
  obtain ⟨w,hw,rfl⟩ := hy
  refine R.S.book_pair_nonneg hz hw tendsto_const_nhds (.of_forall fun i Q => ?_)
  rw [mul_zero, neg_zero]
  exact (R.orth h i Q (z i) (w i)).ge

lemma base_leaf {b d y} (h : b ≠ d) (hy : R.Leaf d y) : 0 ≤ pairing (R.base b) y := by
  obtain ⟨w,hw,rfl⟩ := hy
  apply frameSum_nonneg
  intro j
  let t := A.xkey A.longest j
  change 0 ≤ pairing (R.x _ b t) _
  rw [← R.S.spec.eval_book (R.clean_low t) hw]
  refine R.S.eval_pair_nonneg (R.clean_low t) (R.calm_x ..) hw.calm tendsto_const_nhds
    (.of_forall fun i k Q => ?_)
  rw [mul_zero, neg_zero]
  exact (R.orth h i Q _ (w i)).ge

lemma peak_leaf {b d y} (h : b ≠ d) (hy : R.Leaf d y) : 0 ≤ pairing (R.peak b) y :=
  le_trans (add_nonneg (R.base_leaf h hy) (R.pair_leaf h (R.leaf_full b) hy))
    (pairing_coneAdd_ge ..)

omit [Session.API] in
lemma pre_out (h : A.Fits) (q i) (z w) :
    (R.pre (front q) i).part.same z w ↔ A.out q z = A.out q w := by
  rw [pre, Tile.pre_same]
  constructor
  · intro e
    exact funext fun j => congrFun (congrFun e ()) (A.seat q j)
  · intro e
    funext _ j
    obtain ⟨a,rfl⟩ := h q j
    exact congrFun e a

omit [Session.API] in
lemma L_home (h : A.Fits) (q) : R.L (front q) true = R.home h q := by
  apply congrArg R.S.book
  funext i
  change ((R.reg true).e i).put (R.pre (front q) i).point = _
  rw [← Exhibit.point_read]
  congr 1
  ext z w
  rw [Exhibit.same_read, R.pre_out h, A.solid_rear]
  rfl

lemma color (h : A.Fits) (q : Bool) : R.Color q (both (R.L (front q))) := by
  let p := R.pre (front q)
  refine ⟨fun i => (p i).prod (p i), ?_, ?_⟩
  · symm
    apply R.S.book_add (R.mild_L ..) (R.mild_L ..) R.mild
    refine .of_forall fun i Q => ?_
    have e := ((R.S.P i).book Q).put_prod (Exhibit.plain _)
      (p i).point (p i).point
    rw [Exhibit.put_plain] at e
    rw [Reading.point_prod]
    exact e.symm
  · exact fun i _ _ => and_congr (R.pre_out h q i _ _) (R.pre_out h q i _ _)

lemma full_sum (b) : coneAdd (R.reg b).full (R.reg (!b)).full = R.all.full := by
  cases b
  · exact R.all.add_full
  · rw [coneAdd_comm]; exact R.all.add_full

lemma neg_sum (b) : coneAdd (R.reg b).neg (R.reg (!b)).neg = R.all.neg := by
  cases b
  · exact R.all.add_neg
  · rw [coneAdd_comm]; exact R.all.add_neg

variable [BookAPI] [Session.Moves] [Session.FrameAPI] [TileAPI]

namespace Live
variable {R} (h : R.Live)
include h

theorem duet (o : Cut) (ho : A.Full o.pre) :
    FrameRecovery (both R.base) (both R.peak) R.all.full R.all.neg
      ((Nat.card A.I : ℝ) + Nat.card A.I) ((Nat.card A.I : ℝ) + Nat.card A.I) ∧
    Axes R.base (R.L o) := by
  refine combine R.all.opp ?_ ?_ ?_ h.cross (h.opp_base o ho)
    (fun _ d ne => R.base_leaf ne (R.leaf_L o d))
    (R.pair_leaf (by decide) (R.leaf_L ..) (R.leaf_L ..))
    (h.opp_peak (back false) A.longest true)
    (R.peak_leaf (by decide) (R.leaf_J ..))
  · rw [R.energy_reg _ R.cap_Ω, mul_two]
  · intro b
    rw [← R.neg_sum b]
    exact (h.recovery b).low.enlarge (R.base_leaf (by cases b <;> decide) (R.leaf_neg _))
  · intro b
    rw [← R.full_sum b]
    exact (h.recovery b).high.enlarge (R.peak_leaf (by cases b <;> decide) (R.leaf_full _))

theorem axes (fit : A.Fits) (q : Bool) : Axes R.base (R.L (front q)) :=
  (h.duet _ (fit q)).2

theorem scalar (z) : R.scalar z (both R.base) = both R.base := by
  have gate := R.S.ops.gate (fun i => A.scalar (R.n i) z)
  refine fix (h.duet (front false) A.longest).1 (S := R.scalar z) gate.isometry gate.zero ?_
    (fun b d => h.cross_scalar b d z)
  rw [Record.scalar, Session.Register.neg, R.S.gate_book R.all.mild_neg]
  apply congrArg R.S.book
  funext i
  simp [all, Exhibit.neg, BookPoint.comap_const]

def lens (fit : A.Fits) : R.Lens fit where
  C := both R.base
  x := R.base false
  L q := both (R.L (front q))
  color := R.color fit
  slider q := R.L_home fit q ▸ (h.axes fit q).slider
  fixed := h.scalar

end OAI.NumberTheory.Langlands.WeightMonodromy.Twin.Record.Live
