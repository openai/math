module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Menu
public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Kettle.Petal
import Mathlib.Tactic.Linarith

/-!
# Mixed coupons: payouts
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall Insertion

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I}
  {J : Type*} [LinearOrder J] [Fintype J]
  {Z : Type*}


structure Brew (Z : Type*) (w : Bean X B I) (f : Flare I)
    (J : Type*) [LinearOrder J] [Fintype J] where
  k : Kettle w f
  m : Menu f J w.F.r
  π : Z → X
  gate : Z → ℝ

namespace Brew
variable (b : Brew Z w f J)

def F := b.k.forge b.m.shift b.π
def floor (z : Z) := f.base (b.k.x (b.π z))

def cup (d : Drink I J) : b.F.Coupon where
  collect := b.m.collect d
  keep := b.m.seat d
  κ := b.m.credit d
  pedestal _ := b.m.pedestal d
  gate := b.gate
  apex := (fun _ => b.m.pedestal d) + ∑ j ∈ b.m.seat d, b.F.bid j

def top := (b.cup none).apex

def cap := Fintype.card J * (b.m.milk + f.D)
def trim := Fintype.card J * (b.m.milk + 1)

lemma top_eq (z) :
    b.top z = ∑ j, (b.m.milk + b.F.bid j z) := by
  simp only [top,cup,Menu.pedestal,Menu.seat,Pi.add_apply,Finset.sum_apply,
    Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]

lemma fair (d) : (b.cup d).Fair where
  nonneg := (b.m.credit_pos _).le
  cap := le_rfl
  no_ties h := Menu.served h

def rate (z : Z) (d : Drink I J) (j : J) : ℝ :=
  match d with
  | none => b.F.bid j z
  | some x => if j = x.1 then b.m.shift.intercept j x.2 else b.F.bid j z

lemma apex (d z) : (b.cup d).apex z = ∑ j, (b.m.milk + b.rate z d j) := by
  cases d with
  | none => exact b.top_eq _
  | some x =>
    rw [Finset.sum_add_distrib, ← Finset.add_sum_erase _ (b.rate z _) (Finset.mem_univ x.1)]
    simp only [cup,Menu.pedestal,Menu.seat,Pi.add_apply,Finset.sum_apply,rate,
      ite_true,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,add_assoc]
    congr 2
    exact Finset.sum_congr rfl (fun j hj => (ite_eq_right (Finset.mem_erase.mp hj).1).symm)

lemma share (x z) :
    b.top z - (b.cup (some x)).apex z =
      b.F.bid x.1 z - b.m.shift.intercept x.1 x.2 := by
  simp only [top,cup,Menu.pedestal,Menu.seat,Pi.add_apply,Finset.sum_apply]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x.1)]
  abel

lemma bid (j z) :
    b.F.bid j z ∈ Set.Icc (b.floor z) (b.floor z + 1) := by
  have g := b.k.glow (b.π z)
  refine ⟨b.m.shift.bid_lb g _,(le_add_of_nonneg_right b.m.shift.tol.le).trans ?_⟩
  exact (b.m.shift.bid_ub g j).trans
    (add_le_add le_rfl (by linarith only [f.tiny]))

lemma fares (j d z) :
    b.rate z d j ∈ Set.Icc (1-b.m.milk) f.D := by
  have g := b.k.glow (b.π z)
  obtain ⟨l,u⟩ := b.bid j z
  have bu := u.trans (add_le_of_le_sub_right g.top)
  have both : b.F.bid j z ∈ Set.Icc (1-b.m.milk) f.D := ⟨(b.m.base g).trans l,bu⟩
  cases d with
  | none => exact both
  | some x =>
    simp only [rate]
    split
    · exact b.m.intercept _ x.2.property
    · exact both

private lemma lower (d z a) (ha : 0 ≤ a) (h : ∀ j, a ≤ b.m.milk + b.rate z d j) :
    a ≤ (b.cup d).apex z := by
  have := b.m.exists_seat
  rw [b.apex]
  refine le_trans ?_ (Finset.sum_le_sum (fun j _ => h j))
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  refine le_mul_of_one_le_left ha ?_
  exact_mod_cast Fintype.card_pos (α := J)

lemma pays (d z) : 1 ≤ (b.cup d).apex z :=
  b.lower d z _ zero_le_one (fun j => sub_le_iff_le_add'.mp (b.fares j _ _).1)

lemma capped (d z) : (b.cup d).apex z ≤ b.cap := by
  rw [b.apex]
  apply (Finset.sum_le_sum (fun j _ => add_le_add le_rfl (b.fares j d z).2)).trans
  simp [cap,mul_add]

/-- Almost active drink. -/
def Thin (d : Drink I J) (z : Z) :=
  ∃ A ∈ b.m.collect d, (b.F.grid z).penalty A ≤ 2*b.m.credit d

def ring (z : Z) := (b.F.grid z).close b.m.shift.τ

/-- Scale controlling ticket shop exposure. -/
def stretch (_ : Brew Z w f J) : Drink I J → ℝ
  | none => f.D
  | some _ => 1

variable {b} {z : Z} {d : Drink I J}

lemma active (h : ¬ ((b.cup d).site z).Flat) : 0 < b.gate z ∧ b.Thin d z := by
  obtain ⟨p,A,hA,e⟩ := (b.fair _).active h
  exact ⟨p,A,hA,e.le⟩

lemma Thin.rich (h : b.Thin none z) : 3*f.D/8 ≤ b.floor z ∧ b.k.bloom (b.π z) f.D := by
  have := b.m.exists_seat
  obtain ⟨A,a,c⟩ := h
  have d := (mul_le_mul_of_nonneg_right c
    (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans b.m.warm
  have p := (Menu.mem.mp a).1
  have l := Menu.low a
  exact ⟨Flare.Glow.far (b.m.shift.written (b.k.glow _) b.m.dim p d _ l),
    (b.k.low b.m.shift b.m.dim p d l).2⟩

lemma Thin.pick {x} (h : b.Thin (some x) z) : b.ring z ∈ b.m.collect (some x) := by
  obtain ⟨A,a,c⟩ := h
  have e : A = b.ring z :=
    (b.k.regular _ _).detect b.m.dim (Menu.mem.mp a).1
      ((mul_le_mul_of_nonneg_right c
        (add_nonneg (Nat.cast_nonneg _) zero_le_one)).trans b.m.mild)
  rwa [←e]

lemma Thin.lean {x} (h : b.Thin (some x) z) : b.floor z ≤ 0 ∧ b.k.bloom (b.π z) 1 := by
  have := b.m.exists_seat
  exact b.k.high b.m.shift (Menu.mem.mp h.pick).1 (Menu.high h.pick).1

lemma Thin.bloom (h : b.Thin d z) : b.k.bloom (b.π z) (b.stretch d) := by
  cases d
  · exact h.rich.2
  · exact h.lean.2

lemma Thin.single (h : b.Thin d z) {d'} (h' : b.Thin d' z) : d = d' := by
  cases d <;> cases d'
  · rfl
  · linarith only [h.rich.1,h'.lean.1,f.vast]
  · linarith only [h.lean.1,h'.rich.1,f.vast]
  · exact (Menu.mem.mp h.pick).2.symm.trans (Menu.mem.mp h'.pick).2

lemma Thin.trim {x} (h : b.Thin (some x) z) : b.top z ≤ b.trim := by
  have l (j) : b.F.bid j z ≤ 1 :=
    (b.bid j z).2.trans (by simpa only [zero_add] using add_le_add h.lean.1 (le_refl 1))
  rw [b.top_eq]
  apply (Finset.sum_le_sum (fun j _ => add_le_add le_rfl (l j))).trans
  simp [Brew.trim,mul_add]

lemma Thin.money (h : b.Thin d z) : 2*(b.cup d).κ ≤ (b.cup d).apex z := by
  cases d with
  | some _ => exact b.m.κ_tiny.trans (b.pays _ _)
  | none =>
    refine b.lower _ _ _ (mul_nonneg (by norm_num) (b.fair _).nonneg) (fun j => ?_)
    refine b.m.K_small.trans (h.rich.1.trans ((b.bid j z).1.trans ?_))
    exact le_add_of_nonneg_left (zero_le_one.trans b.m.sweet)

lemma reserve (b : Brew Z w f J) (d z) :
    0 ≤ (b.cup d).tip.shallow z ∧ 0 ≤ (b.cup d).tip.deep z := by
  by_cases h : ((b.cup d).site z).Flat
  · exact ⟨(zero_le_one.trans (b.pays _ _)).trans h.1.le,
      (zero_le_one.trans (b.pays _ _)).trans h.2.le⟩
  have m := (active h).2.money
  have g := (b.fair d).site z
  have pos {a x : ℝ} (t : a - x ≤ a) : 0 ≤ x := by linarith only [t]
  exact ⟨pos (g.shallow_high.trans ((by
      linarith only [(b.fair d).nonneg] : (b.cup d).κ ≤ 2*(b.cup d).κ).trans m)),
    pos (g.deep_high.trans m)⟩
