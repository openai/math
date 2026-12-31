module

public import OAI.NumberTheory.Langlands.Words
public import OAI.NumberTheory.Langlands.Rack.Cut.Cuts
public import OAI.NumberTheory.Langlands.Rack.Majorant
import OAI.NumberTheory.Langlands.Rack.Kernel
import OAI.NumberTheory.Langlands.LMS.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Market of states

In a fixed grade, the states to be priced are triples (A,x,u) up to
isomorphism, where x is a bounded family of points in row A and u a
proposed target point. States add by block sum. There is a ternary
relation of cutting, extending the sum law. With floor prices from
Jensen tests and prescribed monomials free of charge, this forms a
market in the sense of `../Majorant.lean`.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.Rack

variable {C : Ac} [Tensor C] [Rows C]

structure Bid (Ω : Type*) (S : LMS C) (i : Rows.Grade C) where
  A : Row C
  grade : A.grade = i
  x : Ω → S A
  b : HasBound x
  u : S A

namespace Bid

variable {Ω : Type*} {S : LMS C} {i : Rows.Grade C}

lemma same (a b : Bid Ω S i) : a.A.Same b.A :=
  a.grade.trans b.grade.symm

def rel (a b : Bid Ω S i) : Prop :=
  ∃ e : a.A.Iso b.A, (∀ s, S.act e (a.x s) = b.x s) ∧ S.act e a.u = b.u

instance : Setoid (Bid Ω S i) where
  r := rel
  iseqv := {
    refl a := ⟨.refl _, fun _ ↦ S.act_refl _, S.act_refl _⟩
    symm := by
      rintro a b ⟨e,x,u⟩
      exact ⟨e.symm, fun s ↦ by rw [← x, S.act_symm_act], by rw [← u, S.act_symm_act]⟩
    trans := by
      rintro a b c ⟨e,x,u⟩ ⟨f,y,v⟩
      exact ⟨e.trans f, fun s ↦ by rw [S.act_trans,x,y], by rw [S.act_trans,u,v]⟩
  }

def extBid (a b : Bid Ω S i) (w : S (a.same b).sum) : Bid Ω S i :=
  ⟨(a.same b).sum,a.grade, fun s ↦ S.sum (a.same b) (a.x s) (b.x s), a.b.lmsSum _ b.b, w⟩

instance : Add (Bid Ω S i) where
  add a b := extBid a b (S.sum (a.same b) a.u b.u)

def Q (Ω : Type*) (S : LMS C) (i : Rows.Grade C) :=
  Quotient (inferInstance : Setoid (Bid Ω S i))

def q (a : Bid Ω S i) : Q Ω S i := Quotient.mk' a

lemma sound {a b : Bid Ω S i} (h : rel a b) : q a = q b := Quotient.sound h

instance : Add (Q Ω S i) where
  add := Quotient.lift₂ (fun a b ↦ q (a+b)) (by
    rintro a b c d ⟨e,x,u⟩ ⟨f,y,v⟩
    refine sound ⟨e.sum f (a.same b), fun s ↦ ?_, ?_⟩
    · exact (S.act_sum ..).trans (by rw [x,y]; rfl)
    · exact (S.act_sum ..).trans (by rw [u,v]; rfl))

lemma add_q (a b : Bid Ω S i) : q a + q b = q (a+b) := rfl

@[elab_as_elim] lemma rep {motive : Q Ω S i → Prop} (z : Q Ω S i)
    (h : ∀ a, motive (q a)) : motive z := Quotient.inductionOn z h

instance : AddCommSemigroup (Q Ω S i) where
  add_assoc a b c := by
    induction a using rep with | _ a =>
    induction b using rep with | _ b =>
    induction c using rep with | _ c =>
    simp only [add_q]
    exact sound ⟨.sumAssoc (a.same b) (b.same c), fun _ ↦ S.act_sumAssoc .., S.act_sumAssoc ..⟩
  add_comm a b := by
    induction a using rep with | _ a =>
    induction b using rep with | _ b =>
    simp only [add_q]
    exact sound ⟨.sumComm (a.same b), fun _ ↦ S.act_sumComm .., S.act_sumComm ..⟩

inductive Ext : Q Ω S i → Q Ω S i → Q Ω S i → Prop
  | intro (a b : Bid Ω S i) {w} (c : Cut (a.same b) a.u b.u w) :
      Ext (q a) (q b) (q (extBid a b w))

lemma Ext.split (x y : Q Ω S i) : Ext x y (x+y) := by
  induction x using rep with | _ a =>
  induction y using rep with | _ b =>
  exact .intro a b (Cut.split ..)

lemma Ext.sum {x y z u v w : Q Ω S i} (h : Ext x y z) (k : Ext u v w) :
    Ext (x+u) (y+v) (z+w) := by
  obtain @⟨a,b,r,c⟩ := h
  obtain @⟨d,f,t,j⟩ := k
  let l := (a+b).same (d+f)
  let m := (a+d).same (b+f)
  obtain ⟨e,p⟩ := Cut.shuffle S (a.same b) (d.same f) l (a.same d) (b.same f) m
  let z := extBid (a+d) (b+f) (S.act e (S.sum l r t))
  have E : q (extBid a b r + extBid d f t) = q z :=
    sound ⟨e, fun _ ↦ p .., rfl⟩
  rw [add_q,add_q,add_q,E]
  exact .intro _ _ (c.sum j p)

/-! ## Floors -/

variable (J : JensenTest Ω) {A B : Row C}

def toll (x y : Ω → S A) (u v : S A) :=
  A.dim * (gap u v + J.source (fun s ↦ gap (y s) (x s)))

def test (x : Ω → S A) (u z : S A) :=
  A.dim * (gap u z - J.source (fun s ↦ gap (x s) z))

private lemma diff {x y : Ω → S A} (bx : HasBound x) (by' : HasBound y) (u v z : S A) :
    test J x u z ≤ toll J x y u v + test J y v z := by
  have h := J.source.mono (by'.btGap (HasBound.const z))
    ((by'.btGap bx).add (bx.btGap (HasBound.const z)))
    (fun s ↦ gap_triangle (y s) (x s) z)
  rw [Mean.add] at h
  rw [test,test,toll, ← mul_add]
  exact mul_le_mul_of_nonneg_left (by linarith [gap_triangle u v z]) A.dim_pos.le

def raw (a : Bid Ω S i) := ⨆ z, test J a.x a.u z

private lemma le_raw (a : Bid Ω S i) (z) : test J a.x a.u z ≤ raw J a := by
  refine le_ciSup ⟨toll J a.x (fun _ ↦ a.u) a.u a.u, ?_⟩ z
  rintro _ ⟨w,rfl⟩
  exact (diff J a.b (HasBound.const a.u) a.u a.u w).trans
    (add_le_of_nonpos_right (by rw [test, Mean.const,sub_self,mul_zero]))

lemma raw_le {a b : Bid Ω S i} (h : rel a b) : raw J a ≤ raw J b := by
  obtain ⟨e,x,u⟩ := h
  refine ciSup_le fun z ↦ le_trans ?_ (le_raw J b (S.act e z))
  simp only [test, ← x, ← u, S.gap_act, e.dim_eq]
  exact le_rfl

def F : Q Ω S i → ℝ :=
  Quotient.lift (raw J) (fun _ _ h ↦ le_antisymm (raw_le J h) (raw_le J (Setoid.symm h)))

lemma F_le (a : Bid Ω S i) {t : ℝ} (h : ∀ z, test J a.x a.u z ≤ t) : F J (q a) ≤ t :=
  ciSup_le h

lemma le_F (a : Bid Ω S i) (z) : test J a.x a.u z ≤ F J (q a) :=
  le_raw J a z

lemma F_bounds (a : Bid Ω S i) :
    0 ≤ F J (q a) ∧ a.A.dim * (rk a.u - J.source (fun s ↦ rk (a.x s))) ≤ F J (q a) := by
  rw [← mul_zero a.A.dim, ← le_div_iff₀' a.A.dim_pos, ← le_div_iff₀' a.A.dim_pos]
  exact floor_bound a.b (fun z ↦ (le_div_iff₀' a.A.dim_pos).mpr (le_F J a z))

private lemma test_cut (x : Ω → S A) (y : Ω → S B) {h : A.Same B} {u v w}
    (c : Cut h u v w) (r t) :
    test J x u r + test J y v t ≤
      test J (fun s ↦ S.sum h (x s) (y s)) w (S.sum h r t) := by
  have e := J.source.congr (fun s ↦ S.gap_sum h (x s) r (y s) t)
  simp only [Mean.add, Mean.const_mul] at e
  unfold test
  linear_combination c.gaps r t + e

private lemma F_above : Above Ext (F J : Q Ω S i → ℝ) := by
  intro x y z h
  obtain @⟨a,b,w,c⟩ := h
  rw [← le_sub_iff_add_le]
  refine F_le J a fun r ↦ ?_
  rw [le_sub_comm]
  refine F_le J b fun t ↦ ?_
  rw [le_sub_iff_add_le']
  exact (test_cut J a.x b.x c r t).trans (le_F J (extBid a b w) _)

private lemma toll_add (h : A.Same B) (x y : Ω → S A) (z : Ω → S B)
    (u v : S A) (w : S B) :
    toll J (fun s ↦ S.sum h (x s) (z s)) (fun s ↦ S.sum h (y s) (z s))
      (S.sum h u w) (S.sum h v w) = toll J x y u v := by
  have e := J.source.congr (fun s ↦ S.gap_sum h (y s) (x s) (z s) (z s))
  simp only [gap_self, mul_zero, add_zero, Mean.const_mul] at e
  rw [toll,toll,mul_add,e,S.gap_sum,gap_self,mul_zero,add_zero,mul_add]

lemma cost (g : A.grade = i) {x y : Ω → S A} (bx : HasBound x) (by' : HasBound y)
    (u v : S A) :
    Cost (F J) (q ⟨A,g,x,bx,u⟩) (q ⟨A,g,y,by',v⟩) (toll J x y u v) := by
  let a : Bid Ω S i := ⟨A,g,x,bx,u⟩
  let b : Bid Ω S i := ⟨A,g,y,by',v⟩
  intro z
  induction z using rep with | _ c =>
  rw [add_q,add_q]
  refine F_le J (a+c) fun r ↦ ?_
  have e : toll J (a+c).x (b+c).x (a+c).u (b+c).u = toll J x y u v :=
    toll_add J (a.same c) x y c.x u v c.u
  rw [← e]
  exact (diff J (a+c).b (b+c).b _ _ r).trans (add_le_add le_rfl (le_F J (b+c) _))

inductive Free (g : Gens S Ω) : Q Ω S i → Prop
  | intro (a : Bid Ω S i) (h : In J S g a.x) (e : a.u = a.x J.center) : Free g (q a)

lemma market {g : Gens S Ω} (j : Joint J S g) (i : Rows.Grade C) :
    Market (F J : Q Ω S i → ℝ) (Free J g) Ext where
  split := Ext.split
  sum := Ext.sum
  nonneg x := rep x (fun a ↦ (F_bounds J a).1)
  above := F_above J
  free := by
    rintro _ ⟨a,h,e⟩
    refine F_le J a fun z ↦ ?_
    rw [test,e]
    exact mul_nonpos_of_nonneg_of_nonpos a.A.dim_pos.le (sub_nonpos.mpr (j.test h z))
  closed := by
    rintro _ _ ⟨a,h,e⟩ ⟨b,k,d⟩
    exact .intro (a+b) (.sum (a.same b) h k) (congrArg₂ _ e d)
  cover x := by
    induction x using rep with | _ a =>
    let b : Bid Ω S i := ⟨a.A,a.grade,fun _ ↦ 0,.const _,0⟩
    exact ⟨q b, _, .intro b (.const 0) rfl, cost J a.grade a.b b.b a.u b.u⟩

end Bid

end OAI.NumberTheory.Langlands.Rack
