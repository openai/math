module

public import OAI.NumberTheory.Langlands.LatticeModifications.Link.Simplex
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Canvas
public import OAI.NumberTheory.Langlands.LatticeModifications.Insertion.Ledger

/-!
# Gating chunks near a simplex

For the lower contact bound we reserve the tied chunks as a small
height. We cap each chunk's height by a gate (barrier against an early
end of contact), a well (`cap`), and use the competing chamber branch
before capping to lower the aggregate reserved height on the chamber.
This file: pointwise inequalities. In particular any discount forces
a small box of coordinates around contact at all the target depths;
and at such a discount, the caps are inactive in every chunk (under
the charge/well condition and the forest test).
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Link
open Insertion

variable {J C A I : Type*} [Fintype A]

/-- Parameters of the gated offer. -/
structure Dialect (J C A I : Type*) [Fintype A] extends Canvas J C (Option A) I,
    Simplex A where
  /-- Depth target -/
  D : ℝ
  κ : ℝ

namespace Dialect

variable (P : Dialect J C A I)

def unit := P.σ * P.j
def offset := 5 * P.D * P.unit
def shoulder := P.D * P.unit

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]

structure Fit : Prop where
  small_ : P.Small
  dim : 0 < P.d
  κ : 0 < P.κ
  room : 2*P.κ*(P.d+1) ≤ P.τ
  size : 2*P.κ ≤ P.unit
  thresholds (v i) : P.T v i ≤ P.j
  depth : 20 ≤ P.D
  enough : P.d ≤ Fintype.card J

end Dialect

/-- Local raw input at a valuation. -/
structure Speech (A I : Type*) where
  z : A → ℝ
  cap : ℝ
  x : Option A → I → ℝ

namespace Speech

variable (s : Speech A I) (P : Dialect J C A I)

def gate := P.offset + P.σ * P.gate s.z

def box : Prop := ∀ i, s.z i ∈ Set.Icc (-12) (12 / P.a)

structure Good : Prop where
  lo (i) : -P.D ≤ s.z i
  cap : 0 ≤ s.cap
  x (v i) : 0 ≤ s.x v i

variable [LinearOrder J] [LinearOrder C] [Fintype J] [Fintype C]

def grid := P.grid (P.bias s.z) s.x

variable [Nonempty C]

def raw (t : J) := P.offset + (s.grid P).bid t

def chunk (t : J) := min (s.raw P t) (min (s.gate P) s.cap)

/-- Competing branch: a mixture on each tied chunk rather than minimizing.
Not capped. -/
def rival (k : Knot J C P.d) :=
  (∑ t ∈ k.keep, s.raw P t) + (s.grid P).penalty k.colors

def tip (k : Knot J C P.d) :=
  Tip.competing (∑ t ∈ k.keep, s.chunk P t) (s.rival P k) P.κ

lemma chunk_le (t : J) : s.chunk P t ≤ s.raw P t :=
  min_le_left ..

lemma rival_ge (k : Knot J C P.d) :
    ∑ t ∈ k.keep, s.chunk P t ≤ s.rival P k :=
  (Finset.sum_le_sum fun t _ => s.chunk_le P t).trans
    (le_add_of_nonneg_right ((s.grid P).penalty_nonneg _))

variable {P} (f : P.Fit)
include f

lemma tip_good (k : Knot J C P.d) : (s.tip P k).Good P.κ :=
  Tip.good_competing (s.rival_ge ..) f.κ.le

variable {s}

lemma discounted {k : Knot J C P.d} (h : ¬ (s.tip P k).Flat) :
    (s.grid P).penalty k.colors ≤ 2*P.κ ∧
      ∀ t ∈ k.keep, s.raw P t ≤ s.chunk P t + 2*P.κ := by
  have e : s.rival P k - 2*P.κ < ∑ t ∈ k.keep, s.chunk P t :=
    lt_of_not_ge (fun a => h (Tip.flat_competing a f.κ.le))
  rw [rival] at e
  constructor
  · linarith only [e,
      Finset.sum_le_sum (s := k.keep) fun t _ => s.chunk_le P t]
  · intro t ht
    have r := Finset.single_le_sum
      (f := fun t => s.raw P t - s.chunk P t)
      (fun t _ => sub_nonneg.mpr (s.chunk_le ..)) ht
    rw [Finset.sum_sub_distrib] at r
    linarith only [r,e,(s.grid P).penalty_nonneg k.colors]

namespace Good
variable (g : s.Good P)
include g

lemma bias_to_raw (t : J) :
    ∃ v, P.offset + P.σ * (P.bias s.z v - P.j) ≤ s.raw P t := by
  obtain ⟨c,h⟩ := (s.grid P).best t
  obtain ⟨⟨v,i⟩,rfl⟩ := P.label.symm.surjective c
  use v
  apply add_le_add le_rfl
  rw [← h]
  refine le_trans ?_ (f.small_.cost_bounds (P.bias s.z) s.x t v i).1
  refine mul_le_mul_of_nonneg_left ?_ f.small_.sigma.le
  linarith only [g.x v i,f.thresholds v i]

omit [LinearOrder J] [LinearOrder C] [Nonempty C] in
private lemma low (v) : -P.D ≤ Simplex.read s.z v := by
  cases v with
  | none => exact neg_nonpos.mpr (by linarith only [f.depth])
  | some i => exact g.lo i

omit [LinearOrder J] [LinearOrder C] [Nonempty C] in
lemma gate_high : P.shoulder ≤ s.gate P := by
  rw [gate,Simplex.gate,Dialect.offset, Dialect.shoulder,
      ← mul_assoc P.σ, mul_comm (P.σ * _), ← show P.unit = P.σ * P.j from rfl,
      ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg f.small_.sigma.le P.pos.le)
  have : -P.D ≤ Simplex.soon s.z := Finset.le_inf' _ _ fun _ _ => g.low f _
  linarith only [f.depth,this]

lemma raw_high (t) : P.shoulder + 2*P.κ ≤ s.raw P t := by
  obtain ⟨v,h⟩ := g.bias_to_raw f t
  apply le_trans _ h
  refine (add_le_add le_rfl f.size).trans ?_
  rw [Dialect.shoulder, ← add_one_mul, Dialect.offset, Simplex.bias, ← mul_sub_one,
    ← mul_assoc P.σ, mul_comm (P.σ * _), ← show P.unit = P.σ * P.j from rfl, ← add_mul]
  apply mul_le_mul_of_nonneg_right _ (mul_nonneg f.small_.sigma.le P.pos.le)
  have lo : ∑ _ : A, -P.D ≤ ∑ i, s.z i := Finset.sum_le_sum fun i _ => g.lo i
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at lo
  linarith only [f.depth, mul_le_mul_of_nonneg_left lo P.common.le, g.low f v,
    mul_le_mul_of_nonneg_right P.small (show 0 ≤ P.D by linarith only [f.depth])]

lemma chunk_high (t) : 0 ≤ s.chunk P t := by
  have p : 0 ≤ P.shoulder := mul_nonneg (by linarith only [f.depth])
    (mul_nonneg f.small_.sigma.le P.pos.le)
  exact le_min (by linarith only [p,f.κ,g.raw_high f t])
    (le_min (p.trans (g.gate_high f)) g.cap)

lemma within (t) (h : s.raw P t ≤ s.chunk P t + 2*P.κ) :
    P.shoulder ≤ s.cap ∧ s.box P := by
  constructor
  · exact le_trans (le_of_add_le_add_right ((g.raw_high f t).trans h))
      (le_trans (min_le_right ..) (min_le_right ..))
  obtain ⟨v,hv⟩ := g.bias_to_raw f t
  apply P.gate_box (v := v)
  apply le_of_mul_le_mul_left _ f.small_.sigma
  have c : s.chunk P t ≤ P.offset + P.σ * P.gate s.z :=
    le_trans (min_le_right ..) (min_le_left ..)
  have size : 2*P.κ ≤ P.σ*P.j := f.size
  linarith only [hv,c,size,h]
end Good

omit [Nonempty C] in
lemma keeps (k : Knot J C P.d) : k.keep.Nonempty :=
  Finset.card_pos.mp ((k.card_keep f.enough).symm ▸ f.dim)

lemma Good.discount_box (g : s.Good P) {k : Knot J C P.d} (h : ¬ (s.tip P k).Flat) :
    P.shoulder ≤ s.cap ∧ s.box P :=
  let ⟨t,ht⟩ := keeps f k
  g.within f t ((discounted f h).2 _ ht)

lemma Good.deep (g : s.Good P) (k : Knot J C P.d) :
    0 ≤ (s.tip P k).deep := by
  obtain ⟨t,ht⟩ := keeps f k
  have p : 0 ≤ P.shoulder := mul_nonneg (by linarith only [f.depth])
    (mul_nonneg f.small_.sigma.le P.pos.le)
  refine le_min (Finset.sum_nonneg fun _ _ => g.chunk_high f _) (sub_nonneg.mpr ?_)
  apply le_add_of_le_of_nonneg _ ((s.grid P).penalty_nonneg _)
  refine le_trans ((le_add_of_nonneg_left p).trans (g.raw_high f t)) ?_
  exact Finset.single_le_sum (fun t _ => (g.chunk_high f t).trans (s.chunk_le ..)) ht

omit f in
/-- Box certifying the caps are inactive. -/
def Spot (s : Speech A I) (P : Dialect J C A I) : Prop :=
  (∀ i, s.z i ∈ Set.Icc (-1) 1) ∧
  P.offset + 3*P.unit ≤ s.cap

omit [LinearOrder J] [LinearOrder C] [Nonempty C] in
lemma Spot.slot (h : s.Spot P) :
    P.offset + 3*P.unit ≤ min (s.gate P) s.cap ∧
    ∀ v, P.σ * P.bias s.z v ≤ 2*P.unit := by
  obtain ⟨lo,hi⟩ := P.small_box h.1
  refine ⟨le_min (add_le_add le_rfl ?_) h.2, fun v => ?_⟩
  · rw [Dialect.unit,mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by linarith only [lo,P.pos]) f.small_.sigma.le
  · rw [Dialect.unit,mul_left_comm 2]
    exact mul_le_mul_of_nonneg_left (hi v).2 f.small_.sigma.le

variable [Fintype I] [LinearOrder I] {Node : Type*}
    {F : Forest I Node} {K : ℝ} {ready : Node → I → Prop}

omit [Fintype I] in
lemma Spot.inactive (h : s.Spot P) (test : P.Test F K s.x ready) (t : J) :
    s.chunk P t = s.raw P t ∧ (s.grid P).bid t ≤ 2*P.unit := by
  obtain ⟨i,hi⟩ := test.forest.unit none
  have slot := h.slot f
  have u : (s.grid P).bid t ≤ 2*P.unit := le_trans (test.bid_low _ _ hi t)
      (le_trans (mul_le_mul_of_nonneg_left
        (sub_le_self _ (half_pos (test.forest.hier.pos ..)).le) f.small_.sigma.le)
        (slot.2 _))
  refine ⟨min_eq_left (le_trans (add_le_add le_rfl (le_trans u ?_)) slot.1),u⟩
  linarith only [f.size,f.κ]

variable [Nonempty J] [Nonempty I]

lemma discount_forces
    {k : Knot J C P.d} (h : ¬ (s.tip P k).Flat)
    (test : P.Test F K s.x ready)
    (well : P.Hit (P.bias s.z) s.x → P.offset + 3*P.unit ≤ s.cap) :
    k.colors = (s.grid P).close P.τ ∧ P.Hit (P.bias s.z) s.x ∧ s.Spot P := by
  have e : k.colors = (s.grid P).close P.τ :=
    (test.regular _).detect f.dim k.chamber
      ((mul_le_mul_of_nonneg_right (discounted f h).1 (by positivity)).trans f.room)
  have hit : P.Hit (P.bias s.z) s.x :=
    show Chamber _ ((s.grid P).close P.τ) from e ▸ k.chamber
  refine ⟨e,hit, P.near_box ?_, well hit⟩
  intro v w
  obtain ⟨i,hi⟩ := test.bias hit v
  exact (hi w).trans (add_le_add le_rfl (f.thresholds ..))

end Speech
end OAI.NumberTheory.Langlands.LatticeModifications.Link
