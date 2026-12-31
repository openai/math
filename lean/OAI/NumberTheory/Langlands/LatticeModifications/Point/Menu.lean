module

public import OAI.NumberTheory.Langlands.LatticeModifications.Point.Kettle.Stove
import Mathlib.Tactic.Linarith

/-!
# Two-temperature coupons for mixed charge
-/

@[expose] public section
noncomputable section
namespace OAI.NumberTheory.Langlands.LatticeModifications.Point
open Wall Insertion

variable {X B I : Type*} [Fintype B] [LinearOrder I] [OrderTop I] [Fintype I]
  {w : Bean X B I} {f : Flare I}
  {J : Type*} [LinearOrder J] [Fintype J]
  {Z : Type*}


abbrev Drink (I J : Type*) [Top I] :=
  Option (J × {c : Shade I // c ≠ Shade.tip})

/-- Uniform parameters; `milk` is a pedestal, `K` the low-region credit. -/
structure Menu (f : Flare I) (J : Type*) [LinearOrder J] [Fintype J] (r : ℕ) where
  shift : f.Shifted J
  milk : ℝ
  K : ℝ
  κ : ℝ
  dim : 0 < r
  spare : r < Fintype.card J
  positive : 0 < κ
  asc : κ ≤ K
  mild : 2*κ*(r+1) ≤ shift.τ
  warm : 2*K*(r+1) ≤ f.D * f.slack / 2
  cash : Kettle.TrueGold shift
  hot : Till.Cash κ
  cold : Till.Cash K
  cream : Till.Cash milk
  sweet : 1 ≤ milk
  short (c) : c ≠ Shade.tip → f.toll (fun _ => 0) c ∈ Set.Icc (1-milk) 0

namespace Menu
open Finset
variable {r : ℕ} (m : Menu f J r)

include m in
lemma exists_hot {A : J → Finset (Shade I)} (c : Chamber r A) (h : Shade.tip ∉ colors A) :
    ∃ x : J × {c : Shade I // c ≠ Shade.tip}, x.1 ∉ tied A ∧ x.2.val ∈ A x.1 := by
  have e := ((card_tied_le A).trans_eq c.ties_eq).trans_lt m.spare
  obtain ⟨j,hj⟩ : ∃ j, j ∉ tied A := by
    by_contra! b
    rw [eq_univ_of_forall b,card_univ] at e
    exact lt_irrefl _ e
  obtain ⟨a,ha⟩ := c.nonempty j
  refine ⟨⟨j,⟨a,?_⟩⟩,hj,ha⟩
  rintro rfl
  exact h ((mem_colors _).mpr ⟨j,ha⟩)

open Classical in
def route (A : J → Finset (Shade I)) : Drink I J :=
  if h : Chamber r A ∧ Shade.tip ∉ colors A then some (m.exists_hot h.1 h.2).choose else none

open Classical in
def collect (d : Drink I J) :=
  univ.filter (fun A => Chamber r A ∧ m.route A = d)

def credit : Drink I J → ℝ
  | none => m.K
  | some _ => m.κ

def seat (_ : Menu f J r) : Drink I J → Finset J
  | none => univ
  | some x => univ.erase x.1

def pedestal : Drink I J → ℝ
  | none => Fintype.card J * m.milk
  | some x => Fintype.card J * m.milk + m.shift.intercept x.1 x.2

variable {m} {A : J → Finset (Shade I)} {d : Drink I J}

lemma mem : A ∈ m.collect d ↔ Chamber r A ∧ m.route A = d := by
  simp [collect]

lemma low (h : A ∈ m.collect none) : Shade.tip ∈ colors A := by
  obtain ⟨c,q⟩ := mem.mp h
  by_contra! b
  rw [route,dite_eq_left ⟨c,b⟩] at q
  contradiction

lemma high {x} (h : A ∈ m.collect (some x)) :
    Shade.tip ∉ colors A ∧ x.1 ∉ tied A ∧ x.2.val ∈ A x.1 := by
  have q := (mem.mp h).2
  rw [route] at q
  split at q
  · next p =>
    rw [← Option.some.inj q]
    exact ⟨p.2,(m.exists_hot p.1 p.2).choose_spec⟩
  · contradiction

lemma served (h : A ∈ m.collect d) : tied A ⊆ m.seat d := by
  cases d
  · exact subset_univ _
  · intro j hj
    exact mem_erase.mpr ⟨by rintro rfl; exact (high h).2.1 hj, mem_univ _⟩

variable (m)

lemma credit_pos (d) : 0 < m.credit d :=
  match d with
  | none => m.positive.trans_le m.asc
  | some _ => m.positive

lemma fare (d) : Till.Cash (m.pedestal d) := by
  have p := (Till.Cash.nat (Fintype.card J)).mul m.cream
  cases d
  · exact p
  · exact p.add (m.cash.intercept ..)

lemma note (d) : Till.Cash (m.credit d) :=
  match d with
  | none => m.cold
  | some _ => m.hot

include m in
lemma exists_seat : Nonempty J :=
  Fintype.card_pos_iff.mp (m.dim.trans m.spare)

lemma intercept (j) {c} (hc : c ≠ Shade.tip) :
    m.shift.intercept j c ∈ Set.Icc (1-m.milk) f.D := by
  obtain ⟨l,u⟩ := Shift.bounds m.shift.step_pos.le (f.toll (fun _ => 0)) j c
  refine ⟨(m.short _ hc).1.trans l,le_trans u ?_⟩
  linarith only [(m.short _ hc).2,m.shift.room,m.shift.tol,f.tiny,f.vast]

lemma base {x} (g : f.Glow x (f.base x)) : 1-m.milk ≤ f.base x := by
  refine Finset.le_inf' _ _ fun c _ => ?_
  by_cases h : c = Shade.tip
  · subst c
    change _ ≤ f.D - 1
    linarith only [m.sweet,f.vast]
  refine (m.short _ h).1.trans ?_
  rw [f.toll_linear x c]
  exact le_add_of_nonneg_right (mul_nonneg (f.mul_pos c h).le (g.nonneg _))

lemma κ_tiny : 2*m.κ ≤ 1 := by
  have p := m.shift.room
  have z := m.shift.step_pos
  have a : 0 ≤ m.shift.step * (Fintype.card J * Fintype.card (Shade I)) :=
    mul_nonneg z.le (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
  linarith only [p,a,f.tiny,m.mild,mul_nonneg m.positive.le (Nat.cast_nonneg r)]

lemma K_small : 2*m.K ≤ 3*f.D/8 := by
  have z : 0 ≤ f.D := by linarith only [f.vast]
  linarith only [mul_le_mul_of_nonneg_left f.tiny z,z,m.warm,
    mul_nonneg (m.positive.le.trans m.asc) (Nat.cast_nonneg r)]
