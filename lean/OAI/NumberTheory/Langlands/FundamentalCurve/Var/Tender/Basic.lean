module

import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Bundle.SatDegree

public import OAI.NumberTheory.Langlands.FundamentalCurve.Spindle.SpindleNozzle
public import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.Ambient
public import OAI.NumberTheory.Langlands.Degree.OptCharges
public import OAI.NumberTheory.Langlands.ULPlan.Complete
public import OAI.NumberTheory.Langlands.UltralimitLengthConvergence
import OAI.NumberTheory.Langlands.ArithmeticIntersections.Arith.WiresBasic

/-!
# Shifted pricing

We work with Nozzle data (near-full arithmetic cut at its own drifting cost)
in an inner ultralimit. Hardy = finite throughout and score asymptotically neutral.
A soft cut may have arbitrarily bad (−∞) degree; it has asymptotically
neutral positive part and contains a hardy.

* `Hard`: hardy.
* `Settles`: hardy trims a larger cut, possibly at slightly different cost.
* `Soft`: trimmed by some hardy.
-/

@[expose] public section

noncomputable section
namespace OAI.NumberTheory.Langlands.FundamentalCurve.Var

namespace Tender

open scoped Ac
open ArithmeticIntersections Arith Spindle Filter Topology

variable {I : Type} {U : UFrame I} [Serre.Available.{0}]
  {R : Arith} [R.Ambient]
  {G : Type} [Group G] {D : R.wires.SubRightAct (TimeGroup G)}
  {X Y Z : Clear U R}
  {a b : Nozzle D X}

abbrev Dye (X : Clear U R) := amber U R X
abbrev Seeds (X : Clear U R) := ∀ i, Sb ((Dye X).rep i)
abbrev wrap (X : Clear U R) := (rawPlan U R).sub (Dye X)
abbrev purse (X : Clear U R) (i : I) := R.ofN (X.rep i)

theorem rank_wrap (X : Clear U R) (s : Seeds X) :
    Tendsto (fun i => rk (s i)) U.f (𝓝 (rk (wrap X s))) :=
  (U.ranked_transfers (fun _ => R.G)).sb (Dye X) s

theorem tendsto_mass (X : Clear U R) :
    Tendsto (fun i => len _ ((Dye X).rep i)) U.f (𝓝 (len _ X)) :=
  (U.ranked_transfers (fun _ => R.G)) (Dye X)

theorem cut_idle (X : Clear U R) (i : I) :
    (Nozzle.idle D X).cut i = ⊤ := rfl

theorem cut_tensor (a : Nozzle D X) (b : Nozzle D Y) (i : I) :
    (a.tensor b).cut i = (a.cut i).tensor (b.cut i) := by
  rw [Nozzle.cut]
  exact (D.sub.incl.app_rect _ _).trans (R.wires_rect _ _)

variable (a)

theorem score_eq (i : I) :
    a.score i = (purse X i).degree.reward (a.c i) := rfl

def tab (t : ℝ) (i : I) :=
  (purse X i).degree.capacity (a.cut i) (a.c i + t)

def pay (t : ℝ) (i : I) (J : CutTilt (Sb ((Dye X).rep i))) :=
  ((purse X i).degree + J.charges).capacity (a.cut i) (a.c i + t)

theorem pay_nil (t : ℝ) (i : I) : pay a t i [] = tab a t i := by
  simp [pay, tab]

theorem tab_nonneg (t : ℝ) (i : I) : 0 ≤ tab a t i :=
  Degree.capacity_nonneg ..

theorem le_tab {i : I} {s} (hs : s ≤ a.cut i) : a.score i s ≤ tab a 0 i := by
  rw [tab, add_zero, score_eq]
  exact Degree.reward_le_capacity _ _ hs

def Small : Prop := Tendsto (tab a 0) U.f (𝓝 0)

def FiniteAt (i : I) := (purse X i).degree (a.cut i) ≠ ⊥

structure Hard : Prop where
  finite (i : I) : FiniteAt a i
  full : Tendsto (fun i => rk (a.cut i)) U.f (𝓝 (len _ X))
  score : Tendsto (fun i => a.score i (a.cut i)) U.f (𝓝 0)
  small : Small a

structure Settles (b : Nozzle D X) : Prop where
  small : Small a
  hard : Hard b
  diff : Tendsto (fun i => a.c i - b.c i) U.f (𝓝 0)
  below : ∀ᶠ i in U.f, b.cut i ≤ a.cut i

def Soft : Prop := ∃ b, Settles a b

variable {a}

theorem Settles.soft (h : Settles a b) : Soft a := ⟨b, h⟩
theorem Soft.small (h : Soft a) : Small a := h.choose_spec.small

theorem Hard.settles (h : Hard a) : Settles a a :=
  ⟨h.small, h, by simp, .of_forall fun _ => le_rfl⟩

theorem Hard.soft (h : Hard a) : Soft a := h.settles.soft

def massScore (a : Nozzle D X) (i : I) := (a.score i (a.cut i)).toReal

theorem FiniteAt.coe {i} (ha : FiniteAt a i) :
    (massScore a i : EReal) = a.score i (a.cut i) := by
  rw [massScore, score_eq]
  exact EReal.coe_toReal (by simp) (by simpa)

theorem Hard.massScore_zero (ha : Hard a) : Tendsto (massScore a) U.f (𝓝 0) := by
  rw [← EReal.tendsto_coe, EReal.coe_zero]
  exact ha.score.congr fun i => (ha.finite i).coe.symm

theorem Hard.wrap_top (ha : Hard a) : wrap X a.cut = ⊤ := by
  by_contra ne
  have h := rk_strictMono (lt_top_iff_ne_top.mpr ne)
  rw [Sb.rk_top, tendsto_nhds_unique (rank_wrap X a.cut) ha.full] at h
  exact lt_irrefl _ h

theorem Hard.valid (ha : Hard a) : a.Valid where
  finite := ha.finite
  full := ha.wrap_top
  upper ε hε := by
    refine ⟨0, ?_⟩
    have h : Tendsto (tab a 0) U.f (𝓝 0) := ha.small
    filter_upwards [h.eventually_lt tendsto_const_nhds hε] with i hi s hs
    rw [zero_mul, zero_add]
    exact (le_tab a hs).trans (EReal.coe_le_coe hi.le)
  lower ε hε := by
    refine ⟨0, ?_⟩
    have h : Tendsto (tab a 0) U.f (𝓝 0) := ha.small
    filter_upwards [h.eventually_lt (ha.massScore_zero.add_const ε) (by rwa [zero_add])]
      with i hi s hs
    rw [zero_mul, zero_add, ← (ha.finite i).coe, ← EReal.coe_add]
    exact (le_tab a hs).trans (EReal.coe_le_coe hi.le)

theorem hard_idle (X : Clear U R) : Hard (Nozzle.idle D X) := by
  have hd (i : I) : (purse X i).degree ⊤ = 0 := by
    rw [Bundle.degree_apply, Bundle.d_top, (R.neutral_ofN _).deg, EReal.coe_zero]
  constructor
  · intro i
    rw [FiniteAt, cut_idle, hd]
    simp
  · simpa only [cut_idle, Sb.rk_top] using tendsto_mass X
  · simp only [score_eq, cut_idle]
    simp only [Nozzle.idle, Degree.reward, hd, zero_mul, EReal.coe_zero,
      add_zero]
    exact tendsto_const_nhds
  · refine tendsto_const_nhds.congr fun i => (le_antisymm (tab_nonneg _ _ _) ?_)
    rw [tab, add_zero]
    change (purse X i).degree.capacity _ 0 ≤ 0
    apply Degree.capacity_le
    intro s _
    rw [Degree.reward, zero_mul, EReal.coe_zero, add_zero]
    exact (R.neutral_ofN _).nonpos s

end Tender
end OAI.NumberTheory.Langlands.FundamentalCurve.Var
