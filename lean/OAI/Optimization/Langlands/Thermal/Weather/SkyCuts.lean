module

public import OAI.Optimization.Langlands.Thermal.Weather
public import OAI.Combinatorics.Langlands.RankFn

/-!
# The lattice of asymptotically balanced cuts
-/

@[expose] public noncomputable section

open MeasureTheory Filter Topology
open scoped BigOperators
universe u

namespace OAI.Optimization.Langlands.Thermal

variable {C : Climate}

namespace Weather

open Combinatorics.Langlands NumberTheory.Langlands

variable (A : Weather C)

/-- Representatives, with literal order. -/
def Rep := {x : A.Seq // A.deficit x = 0}

theorem closed_pair (x y : A.Rep) :
    A.deficit (x.val ⊔ y.val) = 0 ∧ A.deficit (x.val ⊓ y.val) = 0 := by
  have e := A.deficit_sub x.val y.val
  rw [x.property, y.property] at e
  have := A.deficit_nonneg (x.val ⊔ y.val)
  have := A.deficit_nonneg (x.val ⊓ y.val)
  constructor <;> linarith

instance : Lattice A.Rep :=
  Subtype.lattice (fun x y hx hy => (A.closed_pair ⟨x, hx⟩ ⟨y, hy⟩).1)
    (fun x y hx hy => (A.closed_pair ⟨x, hx⟩ ⟨y, hy⟩).2)

instance : BoundedOrder A.Rep where
  top := ⟨⊤, A.deficit_top⟩
  bot := ⟨⊥, A.deficit_bot⟩
  le_top x := show x.val ≤ ⊤ from le_top
  bot_le x := show ⊥ ≤ x.val from bot_le

theorem balance_rep (x : A.Rep) :
    𝔼 i, A.massLim (some i) x.val = A.massLim none x.val :=
  (sub_eq_zero.mp x.property).symm

theorem valuation_rep (l) (x y : A.Rep) :
    A.massLim l (x ⊔ y).val + A.massLim l (x ⊓ y).val =
      A.massLim l x.val + A.massLim l y.val := by
  have e : A.massLim none (x ⊔ y).val + A.massLim none (x ⊓ y).val =
      A.massLim none x.val + A.massLim none y.val := by
    refine le_antisymm (A.massLim_sub ..) ?_
    simp only [← balance_rep, ← Finset.expect_add_distrib]
    exact av_mono fun i => A.massLim_super ..
  cases l with
  | none => exact e
  | some i =>
    apply le_antisymm _ (A.massLim_super ..)
    have h (j) : 0 ≤ A.massLim (some j) (x ⊔ y).val + A.massLim (some j) (x ⊓ y).val -
        (A.massLim (some j) x.val + A.massLim (some j) y.val) :=
      sub_nonneg.mpr (A.massLim_super ..)
    have d := av_one h i
    simp only [Finset.expect_sub_distrib, Finset.expect_add_distrib, balance_rep,
      e, sub_self, mul_zero, sub_nonpos] at d
    exact d

def weight : RankFn A.Rep where
  toFun x := A.massLim none x.val
  monotone' := fun _ _ h => A.massLim_mono none h
  modular' := A.valuation_rep none

def Cut := A.weight.Quot
instance : Lattice A.Cut := inferInstanceAs (Lattice A.weight.Quot)
instance : BoundedOrder A.Cut := by
  exact RankFn.instBoundedOrderQuot _
instance : Ranked A.Cut := inferInstanceAs (Ranked A.weight.Quot)
instance : MetricSpace A.Cut := Ranked.metricSpace A.Cut
instance : RankMetric A.Cut := by constructor; intros; rfl

def cls : A.Rep → A.Cut := A.weight.mk

@[simp] theorem cls_inf (x y) : A.cls (x ⊓ y) = A.cls x ⊓ A.cls y := rfl
@[simp] theorem cls_sup (x y) : A.cls (x ⊔ y) = A.cls x ⊔ A.cls y := rfl
@[simp] theorem cls_top : A.cls ⊤ = ⊤ := rfl
@[simp] theorem cls_bot : A.cls ⊥ = ⊥ := rfl

theorem rk_cls (x) : rk (A.cls x) = A.massLim none x.val := rfl

theorem onto : Function.Surjective A.cls := A.weight.mk_surjective

theorem onto_le {x y} (h : x ≤ y) : ∃ u v, u ≤ v ∧ A.cls u = x ∧ A.cls v = y := by
  obtain ⟨u, rfl⟩ := A.onto x
  obtain ⟨v, rfl⟩ := A.onto y
  exact ⟨u ⊓ v, v, inf_le_right, inf_eq_left.mpr h, rfl⟩

def read {T : Sort*} (f : A.Rep → T) (x : A.Cut) : T := f (A.onto x).choose

theorem read_cls {T : Sort*} (f : A.Rep → T)
    (h : ∀ x y, x ≤ y → A.cls x = A.cls y → f x = f y) (x) :
    A.read f (A.cls x) = f x := by
  let y := (A.onto (A.cls x)).choose
  have e : A.cls y = A.cls x := (A.onto _).choose_spec
  have d : A.cls (y ⊓ x) = A.cls x := by simp [e]
  exact (h _ _ inf_le_left (d.trans e.symm)).symm.trans (h _ _ inf_le_right d)

def ν (l : C.Leg) : A.Cut → ℝ := A.read fun x => A.massLim l x.val

theorem ν_cls (l x) : A.ν l (A.cls x) = A.massLim l x.val := by
  apply A.read_cls
  intro y z hyz e
  have j : A.massLim none y.val = A.massLim none z.val := congrArg rk e
  cases l with
  | none => exact j
  | some i =>
    have h (i) : 0 ≤ A.massLim (some i) z.val - A.massLim (some i) y.val :=
      sub_nonneg.mpr (A.massLim_mono _ hyz)
    have d := av_one h i
    rw [Finset.expect_sub_distrib, balance_rep, balance_rep, j, sub_self, mul_zero] at d
    linarith [h i]

theorem lim_ν (l x) : Tendsto (fun n => (A.F n).μ l (x.val n)) sky (𝓝 (A.ν l (A.cls x))) := by
  rw [ν_cls]
  exact A.lim_mass ..

theorem lim_zero (x : A.Rep) :
    Tendsto (fun n => (A.F n).gap (x.val n)) sky (𝓝 0) := by
  have h := A.lim_gap x.val
  rwa [x.property] at h

end Weather
end OAI.Optimization.Langlands.Thermal
