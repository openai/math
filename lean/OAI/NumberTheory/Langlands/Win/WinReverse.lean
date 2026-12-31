module

public import OAI.NumberTheory.Langlands.Win.Clock.WinClock
public import OAI.NumberTheory.Langlands.OpLength
public import OAI.NumberTheory.Langlands.AbelOp
import OAI.NumberTheory.Langlands.Length.LengthBasic
import Mathlib.Tactic.Linarith

/-! # Reversal of windows, also with clocks -/

@[expose] public section
noncomputable section
set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.Win

open scoped Ac
variable {C : Ac}

/-- Negate endpoints and reverse variance. -/
@[instance_reducible] def rev (X : Win C) : Win C.op :=
  mk (fun a b => (X (-b) (-a)).op) (fun _ _ _ _ => (X.ch ..).op)
    (by simp) (fun h i j k =>
      congrArg Mor.op (X.ch_trans (neg_le_neg k) (neg_le_neg j) (neg_le_neg i) (neg_le_neg h)))

@[instance_reducible] def reverse (C : Ac) : AF (Win C).op (Win C.op) where
  obj X := rev X.unop
  map f := mkMor (fun _ _ => (f.unop.seg _ _).op)
    (fun h k => congrArg Mor.op (f.unop.seg_nat (neg_le_neg k) (neg_le_neg h)).symm)
  map_aid _ := Mor.seg_ext fun _ _ => rfl
  map_add _ _ := Mor.seg_ext fun _ _ => rfl
  map_seq _ _ := Mor.seg_ext fun _ _ => rfl

variable {X : Win C} {r : ℝ} [Abel C] [Measured C]

variable [Abel C.op]

lemma Law.rev (h : Law X r) : Law (rev X) r where
  zero k := congrArg Mor.op (h.zero (neg_le_neg k))
  cut k l := ShortExactA.op_iff.mpr (h.cut (neg_le_neg l) (neg_le_neg k))
  len {a b} k := by
    change Langlands.len C (X (-b) (-a)) = _
    simpa [sub_eq_add_neg,add_comm] using h.len (neg_le_neg k)

namespace Clock

variable (c : Clock X)
variable {a b d e : ℝ}

/-- Tick with equivalent target endpoints; API removes endpoint bookkeeping. -/
def tick (s d e : ℝ) (U : Sb (X a b)) : Sb (X d e) :=
  (X.ch _ _ d e).push (c.move s U)

omit [Abel C.op]

lemma tick_len {s : ℝ} (hd : a + s = d) (he : b + s = e) (U : Sb (X a b)) :
    (len C).sb (c.tick s d e U) = (len C).sb U := by
  subst d e
  simp [tick,c.len_move]

lemma tick_zero (ha : a = d) (hb : b = e) (U : Sb (X a b)) :
    c.tick 0 d e U = (X.ch d e a b).pull U := by
  subst d e
  unfold tick
  rw [c.move_zero, ← Mor.seq_push,X.ch_trans (by simp) (by simp) (by simp) (by simp)]
  simp

lemma tick_both {s a' b' d' e' : ℝ} (p : a ≤ d) (q : b ≤ e)
    (ha : a+s = a') (hb : b+s = b') (hd : d+s = d') (he : e+s = e') :
    (∀ U, c.tick s d' e' ((X.ch a b d e).push U) = (X.ch ..).push (c.tick s a' b' U)) ∧
    (∀ U, c.tick s a' b' ((X.ch a b d e).pull U) = (X.ch ..).pull (c.tick s d' e' U)) := by
  subst a' b' d' e'
  simp [tick,c.move_push s p q,c.move_pull s p q]

omit [Measured C] in
private lemma recenter {a' b' d' e' : ℝ}
    (ha : a = d) (hb : b = e) (ha' : a = a') (hb' : b = b')
    (hd : d = d') (he : e = e') (U : Sb (X a b)) :
    (X.ch _ _ d' e').push ((X.ch _ _ d e).push U) =
    (X.ch d' e' a' b').pull ((X.ch _ _ a' b').push U) := by
  subst_vars; simp

lemma tick_add {s t a' b' d' e' : ℝ}
    (ha : a+s = a') (hb : b+s = b')
    (p : a'+t = d') (q : b'+t = e')
    (hd : a+(s+t) = d) (he : b+(s+t) = e) (U : Sb (X a b)) :
    c.tick (s+t) d e U = (X.ch ..).pull (c.tick t d' e' (c.tick s a' b' U)) := by
  subst a' b'
  unfold tick
  rw [X.ch_self, Mor.aid_push,c.move_add]
  exact recenter (add_assoc ..) (add_assoc ..) p q hd he _

lemma tick_advance {s : ℝ} (hs : 0 ≤ s) (hd : a + s = d) (he : b + s = e) (U : Sb (X a b)) :
    (X.ch _ _ d e).push U ≤ c.tick s d e U := by
  subst d e
  simpa only [tick,X.ch_self,Mor.aid_push] using c.advance s hs U

lemma tick_retard {s : ℝ} (hs : 0 ≤ s) (hd : a + -s = d) (he : b + -s = e) (U : Sb (X a b)) :
    c.tick (-s) d e U ≤ (X.ch ..).pull U := by
  apply (Mor.gc _ ..).mp
  have ea : d+s = a := by linarith
  have eb : e+s = b := by linarith
  refine (c.tick_advance hs ea eb _).trans (le_of_eq ?_)
  simpa [c.tick_zero rfl rfl] using
    (c.tick_add hd he ea eb (d := a) (e := b) (by simp) (by simp) U).symm

include c in
lemma tick_mass {s : ℝ} (hd : a + s = d) (he : b + s = e) :
    len C (X d e) = len C (X a b) := by
  have h (a b s d e : ℝ) (hd : a + s = d) (he : b + s = e) :
      len C (X a b) ≤ len C (X d e) := by
    rw [← (len C).sb_top, ← (len C).sb_top, ← c.tick_len hd he]
    exact (len C).sb_mono le_top
  exact le_antisymm (h _ _ (-s) _ _ (by linarith) (by linarith)) (h _ _ s _ _ hd he)

end Clock

variable {a b d e : ℝ}

omit [Measured C] in
lemma unop_push (U : Sb (rev X a b)) (d e : ℝ) :
    (((rev X).ch a b d e).push U).unop = (X.ch (-e) (-d) (-b) (-a)).pull U.unop :=
  Sb.unop_push ..

omit [Measured C] in
lemma unop_pull (U : Sb (rev X d e)) (a b : ℝ) :
    (((rev X).ch a b d e).pull U).unop = (X.ch (-e) (-d) (-b) (-a)).push U.unop :=
  Sb.unop_pull ..

namespace Clock
variable (c : Clock X)

def rewind (s : ℝ) (U : Sb (rev X a b)) : Sb (rev X (a+s) (b+s)) :=
  (c.tick (-s) (-(b+s)) (-(a+s)) U.unop).op

lemma unop_rewind (s : ℝ) (U : Sb (rev X a b)) :
    (c.rewind s U).unop = c.tick (-s) (-(b+s)) (-(a+s)) U.unop :=
  Sb.unop_op _

private lemma opp (x s : ℝ) : -x + -s = -(x+s) := (neg_add _ _).symm

private lemma len_undo (U : Sb (rev X a b)) :
    (len _).sb U = len C (X (-b) (-a)) - (len C).sb U.unop :=
  (congrArg (len _).sb (Sb.op_unop U).symm).trans (len_sb_op U.unop)

def reversed : Clock (rev X) where
  move s := c.rewind s
  mono s _ _ _ _ h := Sb.op_le_op.mpr (Mor.push_mono _ (c.mono _ (Sb.unop_le_unop.mpr h)))
  len_move s _ _ U := by
    rw [len_undo, len_undo U, unop_rewind]
    exact congrArg₂ (· - ·) (c.tick_mass (opp _ _) (opp _ _))
      (c.tick_len (opp _ _) (opp _ _) _)
  move_push s _ _ _ _ h k U := by
    rw [← Sb.unop_inj, unop_push, unop_rewind, unop_rewind, unop_push]
    exact (c.tick_both (neg_le_neg k) (neg_le_neg h)
      (opp _ _) (opp _ _) (opp _ _) (opp _ _)).2 _
  move_pull s _ _ _ _ h k U := by
    rw [← Sb.unop_inj, unop_pull, unop_rewind, unop_rewind, unop_pull]
    exact (c.tick_both (neg_le_neg k) (neg_le_neg h)
      (opp _ _) (opp _ _) (opp _ _) (opp _ _)).1 _
  move_zero U := by
    rw [← Sb.unop_inj, unop_push, unop_rewind, neg_zero]
    exact c.tick_zero (by simp) (by simp) _
  move_add s t _ _ U := by
    rw [← Sb.unop_inj, unop_push, unop_rewind, unop_rewind, unop_rewind, neg_add s t]
    exact c.tick_add (opp _ _) (opp _ _) (opp _ _) (opp _ _) (by linarith) (by linarith) _
  advance s hs _ _ U := by
    rw [← Sb.unop_le_unop, unop_push, unop_rewind]
    exact c.tick_retard hs (opp _ _) (opp _ _) _

lemma unop_reversed_move (s : ℝ) (U : Sb (rev X a b)) :
    (c.reversed.move s U).unop =
      (X.ch _ _ (-(b+s)) (-(a+s))).push (c.move (-s) U.unop) :=
  unop_rewind ..

end Clock
end OAI.NumberTheory.Langlands.Win
