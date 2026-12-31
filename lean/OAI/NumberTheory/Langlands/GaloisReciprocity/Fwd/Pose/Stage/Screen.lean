module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Excess
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.GapDepth

public import OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage.Page
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Specialization.SpecializationBasic
public import OAI.NumberTheory.Langlands.Subrank.SubrankQuotient

/-!
# Screens

The metric quotient in any fixed sample window. Global rank is the mass of
component ranks, possible since sum of depths has a finite ultralimit.
-/

@[expose] public section

noncomputable section

open Set MeasureTheory Filter
open scoped Topology InnerProductSpace ComplexConjugate

namespace OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage

open ArithmeticIntersections
open scoped Ac
open Arith

variable (d : Stage)

namespace Page

variable {d} (J : d.Page) (A : d.R.Bundle)

abbrev red (t : Row) := (d.P.place t.2).reduce 0 (J.depth t)

/-- Arrays of local cuts. -/
abbrev Panel := (t : Row) → Sb (J.red t A.obj)

abbrev sp (t : Row) := (d.P.spec t.2).sp 0 (J.depth t) A

theorem rk_sp :
    ∀ᶠ t in J.samples, ∀ x, rk (J.sp A t x) = J.depth t * rk x := by
  filter_upwards [J.depth_pos] with t ht x
  rw [sp, Specialization.rk_sp, d.weight, one_mul]
  simp [width, ht.le]

theorem rk_mass (X : J.Panel A) :
    J.Mass (fun t => rk (X t)) (J.value (fun t => rk (X t))) := by
  refine (J.depth_mass.mul_const (rk (⊤ : A.Cut))).smaller ?_
  filter_upwards [J.rk_sp A] with t h
  rw [← h, sp, Specialization.sp_top]
  exact ⟨(rk_sb_bot.symm.trans_le (rk_mono bot_le)), rk_mono le_top⟩

def subrank : Subrank (J.Panel A) where
  toFun X := J.value (fun t => rk (X t))
  mono _ _ h := (J.rk_mass A _).le (J.rk_mass A _) (.of_forall fun t => rk_mono (h t))
  mod X Y := (Mass.add (J.rk_mass A _) (J.rk_mass A _)).unique <| by
    refine ((J.rk_mass A X).add (J.rk_mass A Y)).congr ?_
    exact .of_forall fun t => (rk_sup_add_rk_inf _ _).symm

/-- Screen of a bundle over this page. -/
abbrev Screen := (J.subrank A).Space

variable {A} in
abbrev hit := (J.subrank A).proj

variable {J A} (X Y : J.Panel A)

theorem mass_hit : J.Mass (fun t => rk (X t)) (rk (J.hit X)) := J.rk_mass A X

theorem mass_hit_gap :
    J.Mass (fun t => gap (X t) (Y t)) (gap (J.hit X) (J.hit Y)) :=
  (mass_hit X).sub (mass_hit (X ⊓ Y))

theorem mass_hit_dist :
    J.Mass (fun t => rdist (X t) (Y t)) (rdist (J.hit X) (J.hit Y)) :=
  (mass_hit_gap X Y).add (mass_hit_gap Y X)

theorem hit_le_hit (h : ∀ᶠ t in J.samples, X t ≤ Y t) : J.hit X ≤ J.hit Y := by
  rw [← gap_eq_zero]
  exact (mass_hit_gap X Y).unique (J.mass_zero.congr (h.mono fun _ ht => (gap_eq_zero.mpr ht).symm))

theorem hit_eq_hit (h : ∀ᶠ t in J.samples, X t = Y t) : J.hit X = J.hit Y :=
  le_antisymm (hit_le_hit _ _ (h.mono fun _ ht => ht.le)) (hit_le_hit _ _ (h.mono fun _ ht => ht.ge))

@[simp] theorem hit_bot : J.hit (⊥ : J.Panel A) = ⊥ := rfl
@[simp] theorem hit_top : J.hit (⊤ : J.Panel A) = ⊤ := rfl
@[simp] theorem hit_inf : J.hit (X ⊓ Y) = J.hit X ⊓ J.hit Y := rfl
@[simp] theorem hit_sup : J.hit (X ⊔ Y) = J.hit X ⊔ J.hit Y := rfl

instance : RankMetric (J.Screen A) := ⟨fun _ _ => rfl⟩

variable (J A) (x y : Row → A.Cut)

def showPanel : J.Panel A := fun t => J.sp A t (x t)
def print : J.Screen A := J.hit (J.showPanel A x)

theorem print_le_print (h : ∀ᶠ t in J.samples, x t ≤ y t) : J.print A x ≤ J.print A y :=
  hit_le_hit _ _ (h.mono fun _ ht => Specialization.sp_mono _ _ _ _ ht)

theorem print_mono : Monotone (J.print A) :=
  fun _ _ h => print_le_print _ _ _ _ (.of_forall h)

@[simp] theorem print_bot : J.print A ⊥ = ⊥ := by
  rw [← hit_bot]
  exact hit_eq_hit _ _ (.of_forall fun _ => Specialization.sp_bot ..)
@[simp] theorem print_top : J.print A ⊤ = ⊤ := by
  rw [← hit_top]
  exact hit_eq_hit _ _ (.of_forall fun _ => Specialization.sp_top ..)

theorem mass_print :
    J.Mass (fun t => J.depth t * rk (x t)) (rk (J.print A x)) :=
  (mass_hit _).congr ((J.rk_sp A).mono fun _ ht => ht _)

theorem rk_print (c) (h : ∀ᶠ t in J.samples, rk (x t) = c) :
    rk (J.print A x) = J.slot.mass * c :=
  (J.mass_print A x).unique <|
    (J.depth_mass.mul_const c).congr (h.mono fun _ ht => by rw [ht])

/-- Fixed specialization to screen. -/
def fixed : RankMono A.Cut (J.Screen A) where
  toFun x := J.print A (fun _ => x)
  monotone _ _ h := J.print_mono A (fun _ => h)
  map_bot := J.print_bot A
  map_top := J.print_top A
  scale := J.slot.mass
  scale_nonneg := J.slot.mass_pos.le
  rk_apply _ := J.rk_print A _ _ (.of_forall fun _ => rfl)


@[simp] theorem fixed_scale : (J.fixed A).scale = J.slot.mass := rfl

@[simp] theorem rk_bot : rk (⊥ : J.Screen A) = 0 := by
  rw [← (J.fixed A).map_bot, RankMono.rk_apply]
  simp

/-- Meet specializes exactly; equivalently, join does. -/
def Exact := J.print A (x ⊓ y) = J.print A x ⊓ J.print A y

theorem print_suba :
    rk (J.print A (x ⊔ y)) + rk (J.print A (x ⊓ y)) =
    rk (J.print A x) + rk (J.print A y) :=
  ((J.mass_print A _).add (J.mass_print A _)).unique <|
    ((J.mass_print A x).add (J.mass_print A y)).congr (.of_forall fun _ => by
      rw [Pi.inf_apply,Pi.sup_apply,← mul_add, ← mul_add,rk_sup_add_rk_inf])

theorem gap_print_le :
    gap (J.print A x) (J.print A y) ≤ rk (J.print A x) - rk (J.print A (x ⊓ y)) :=
  sub_le_sub_left (rk_mono (le_inf (J.print_mono A inf_le_left) (J.print_mono A inf_le_right))) _

theorem exact_of_gap
    (h : rk (J.print A x) - rk (J.print A (x ⊓ y)) ≤ gap (J.print A x) (J.print A y)) :
    J.Exact A x y :=
  eq_of_le_of_rk_ge
    (le_inf (J.print_mono A inf_le_left) (J.print_mono A inf_le_right))
    (sub_le_sub_iff_left .. |>.mp h)


variable {J A x y}

theorem Exact.inf (h : J.Exact A x y) : J.print A (x ⊓ y) = J.print A x ⊓ J.print A y := h

theorem Exact.sup (h : J.Exact A x y) : J.print A (x ⊔ y) = J.print A x ⊔ J.print A y := by
  apply Eq.symm
  refine eq_of_le_of_rk_ge (sup_le (J.print_mono A le_sup_left) (J.print_mono A le_sup_right)) ?_
  have e := J.print_suba A x y
  rw [h.inf, ← rk_sup_add_rk_inf (J.print A x)] at e
  exact (add_right_cancel e).le

theorem Exact.gap (h : J.Exact A x y) :
    gap (J.print A x) (J.print A y) = rk (J.print A x) - rk (J.print A (x ⊓ y)) := by
  rw [h.inf]; rfl

end Page

theorem pages_rank (B : Box d.L) (A : d.R.Bundle) (x : Row → A.Cut) :
    rk ((d.thin B).print A x) = rk ((d.deep B).print A x) :=
  ((d.thin B).mass_print A x).unique <|
    ((d.deep B).mass_print A x).to_thin.congr (.of_forall fun _ => (mul_assoc ..).symm)


theorem pages_gap (B : Box d.L) (A : d.R.Bundle) (x y : Row → A.Cut) :
    gap ((d.thin B).print A x) ((d.thin B).print A y) ≤
    gap ((d.deep B).print A x) ((d.deep B).print A y) := by
  let J := d.thin B
  let K := d.deep B
  refine (Page.mass_hit_gap _ _).le (Page.mass_hit_gap _ _).to_thin ?_
  filter_upwards [J.depth_pos,K.depth_pos,
    (d.factor_small.comp (d.samples_tendsto B)).eventually
      (ge_mem_nhds zero_lt_one)] with t hj hk hm
  have h : J.depth t ≤ K.depth t := mul_le_of_le_one_left hk.le hm
  have g := (d.P.spec t.2).monotoneOn_gap (x t) (y t) hj hk h
  rw [div_le_div_iff₀ hj hk] at g
  refine le_of_mul_le_mul_right ?_ hk
  apply g.trans_eq
  rw [mul_comm (d.factor ..),mul_assoc]
  rfl

theorem Page.Exact.deep {d : Stage} {B : Box d.L} {A} {x y}
    (h : (d.thin B).Exact A x y) : (d.deep B).Exact A x y := by
  apply Page.exact_of_gap
  rw [← d.pages_rank, ← d.pages_rank, ← h.gap]
  apply pages_gap

end OAI.NumberTheory.Langlands.GaloisReciprocity.Fwd.Pose.Stage
