module

public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.World
public import OAI.NumberTheory.Langlands.LatticeModifications.PIT.Budget
import OAI.NumberTheory.Langlands.LatticeModifications.PIT.TesterGrain
import Mathlib.Tactic.Linarith

/-!
# Tender estimates

For annual fusions within a Fog. The input is an array of costs,
normalized by units, possibly varying by term.
Given uniform estimates, e.g., fees of all terms tend
uniformly to 0 (Minute), how can one move these to output costs?

* Uniformization via selectors.
* Tender API: from uniform estimates on an array of real numbers, infer
  estimates for the sequence of their bounded-mass weighted sums.
* Balanced fusions are designed precisely for applying this lemma.
  They in particular give a Budget: Minute input costs imply output
  cost tends to zero.
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.LatticeModifications.PIT

open Filter
open scoped Topology

variable {I : Type} {J : I → Type}

/-- Uniform upper boundedness across terms. -/
def Limited (U : UFrame I) (x : ∀ i, J i → ℝ) :=
  ∃ c, ∀ᶠ i in U.f, ∀ j, x i j ≤ c

/-- Uniform convergence to c across terms. -/
def UniformBill (U : UFrame I) (x : ∀ i, J i → ℝ) (c : ℝ) :=
  Low U x c ∧ Low U (fun i j => -x i j) (-c)

variable {U : UFrame I} {X : I → Type}

theorem Low.limited {x : ∀ i, J i → ℝ} {c} (h : Low U x c) : Limited U x :=
  ⟨_, h (c+1) (lt_add_one c)⟩

theorem Limited.select [∀ i, Finite (J i)] (sample : ∀ i, J i → X i)
    (probe : ∀ i, X i → ℝ)
    (h : ∀ a : ∀ i, X i, (∀ᶠ i in U.f, ∃ j, sample i j = a i) →
      ∃ d, ∀ᶠ i in U.f, probe i (a i) ≤ d)
    (spare : ∀ i, Nonempty (X i)) :
    Limited U (fun i j => probe i (sample i j)) := by
  by_cases e : ∀ᶠ i in U.f, Nonempty (J i)
  · have hmax : ∀ᶠ i in U.f, ∃ a, (∃ j, sample i j = a) ∧ ∀ j, probe i (sample i j) ≤ probe i a := by
      filter_upwards [e] with i hi
      obtain ⟨j, hj⟩ := Finite.exists_max (fun j => probe i (sample i j))
      exact ⟨_, ⟨j, rfl⟩, hj⟩
    obtain ⟨a, ha⟩ := U.eventually_exists.mp hmax
    obtain ⟨d, hd⟩ := h a (ha.mono (fun _ => And.left))
    exact ⟨d, (ha.and hd).mono (fun _ hx j => (hx.1.2 j).trans hx.2)⟩
  · rw [← Ultrafilter.eventually_not] at e
    exact ⟨0, e.mono (fun _ hempty j => (hempty ⟨j⟩).elim)⟩

theorem UniformBill.select (sample : ∀ i, J i → X i)
    (probe : ∀ i, X i → ℝ) {c}
    (h : ∀ a : ∀ i, X i, (∀ᶠ i in U.f, ∃ j, sample i j = a i) →
      Tendsto (fun i => probe i (a i)) U.f (𝓝 c))
    (spare : ∀ i, Nonempty (X i)) :
    UniformBill U (fun i j => probe i (sample i j)) c :=
  ⟨Low.select sample probe (fun a ha _ hd => (h a ha).eventually_le_const hd) spare,
    Low.select sample (fun i j => -probe i j)
      (fun a ha _ hd => (h a ha).neg.eventually_le_const hd) spare⟩

section
variable [∀ i, Fintype (J i)]

/-- An eventual weighted sum with bounded mass. -/
structure Tender (U : UFrame I) (mass : I → ℝ)
    (input : ∀ i, J i → ℝ) (bill : I → ℝ) : Prop where
  bounded : ∃ c, ∀ᶠ i in U.f, mass i ≤ c
  sum : ∀ᶠ i in U.f, ∃ v : J i → ℝ, (∀ j, 0 ≤ v j) ∧ ∑ j, v j = mass i ∧
    bill i = ∑ j, input i j * v j

namespace Tender

variable {mass : I → ℝ} {x : ∀ i, J i → ℝ} {b : I → ℝ}
  (t : Tender U mass x b) {c : ℝ}

include t

theorem congr {b'} (e : b =ᶠ[U.f] b') : Tender U mass x b' where
  bounded := t.bounded
  sum := by filter_upwards [t.sum,e] with i hi he; rwa [← he]

theorem neg : Tender U mass (fun i j => -x i j) (fun i => -b i) where
  bounded := t.bounded
  sum := by simpa using t.sum

theorem bound (h : ∀ᶠ i in U.f, ∀ j, x i j ≤ c) : ∀ᶠ i in U.f, b i ≤ mass i * c := by
  filter_upwards [t.sum, h] with i hi he
  obtain ⟨v, hv, e, s⟩ := hi
  rw [s, ← e, mul_comm _ c, Finset.mul_sum]
  exact Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (he j) (hv j)

theorem low (h : Low U x c) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ i in U.f, b i ≤ mass i * c + ε := by
  obtain ⟨d,hd⟩ := t.bounded
  let r := max d 1
  have hr : 0 < r := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have k : 0 < ε/r := div_pos hε hr
  filter_upwards [t.bound (h (c + ε/r) (lt_add_of_pos_right c k)), hd] with i hi hd
  rw [mul_add] at hi
  refine hi.trans (add_le_add le_rfl ?_)
  calc _ ≤ r * (ε/r) := mul_le_mul_of_nonneg_right (hd.trans (le_max_left _ _)) k.le
       _ = ε := mul_div_cancel₀ ε hr.ne'

theorem limited (h : Limited U x) :
    ∃ c, ∀ᶠ i in U.f, b i ≤ c := by
  obtain ⟨d,hd⟩ := t.bounded
  obtain ⟨c,hc⟩ := h
  refine ⟨d * max c 0, ?_⟩
  filter_upwards [t.bound (hc.mono (fun _ k j => (k j).trans (le_max_left c 0))), hd] with i hi hd
  exact hi.trans (mul_le_mul_of_nonneg_right hd (le_max_right ..))

theorem minute (hb : ∀ i, 0 ≤ b i) (h : Minute U x) :
    Tendsto b U.f (𝓝 0) := by
  refine tendsto_order.2 ⟨fun _ hd => .of_forall fun i => hd.trans_le (hb i), fun d hd => ?_⟩
  filter_upwards [t.low h (d/2) (half_pos hd)] with i hi
  rw [mul_zero, zero_add] at hi
  exact hi.trans_lt (half_lt_self hd)

theorem dust (hb : ∀ i, 0 ≤ b i) (h : Limited U x) (k : Tendsto mass U.f (𝓝 0)) :
    Tendsto b U.f (𝓝 0) := by
  obtain ⟨c,hc⟩ := h
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using k.mul_const c) (.of_forall hb) (t.bound hc)

theorem uniform (h : UniformBill U x c) :
    Tendsto (fun i => b i - mass i * c) U.f (𝓝 0) := by
  apply tendsto_order.2
  constructor
  · intro d hd
    filter_upwards [t.neg.low h.2 (-d/2) (half_pos (neg_pos.mpr hd))] with i hi
    linarith
  · intro d hd
    filter_upwards [t.low h.1 (d/2) (half_pos hd)] with i hi
    linarith

theorem tendsto (h : UniformBill U x c) {d} (k : Tendsto mass U.f (𝓝 d)) :
    Tendsto b U.f (𝓝 (d*c)) := by
  simpa only [zero_add, sub_add_cancel] using (t.uniform h).add (k.mul_const c)

end Tender
end

variable {g : Fog I} {u : ∀ i, J i → ℝ}
  {F : ∀ i, Fuse (fun _ : J i => g.C i) (g.C i)}

abbrev inputs (g : Fog I) (u : ∀ i, J i → ℝ) (X : ∀ i, J i → g.C i) :=
  fun i j => (g.p i).ν (X i j) / u i j

namespace Balanced

variable [∀ i, Fintype (J i)] {mass : I → ℝ}
  (h : Balanced g u mass F) (X : ∀ i, J i → g.C i)

include h

theorem tender :
    Tender g.U mass (inputs g u X) (g.cost (fun i => (F i).obj (X i))) where
  bounded := h.loose
  sum := .of_forall fun i => by
    obtain ⟨v, hv, e, s⟩ := h.law i
    exact ⟨v, hv, e, s _⟩

theorem tender_iso (x : ∀ i, g.C i) (e : ∀ᶠ i in g.U.f, Nonempty (IsoA ((F i).obj (X i)) (x i))) :
    Tender g.U mass (inputs g u X) (g.cost x) :=
  (h.tender X).congr (e.mono fun i k => congrArg (· / _) ((g.p i).iso k.some))

theorem budget : Budget g u F :=
  fun X => (h.tender X).minute (g.nonneg _)

end Balanced

namespace Budget

variable (h : Budget g u F)
include h

theorem tendsto (X : ∀ i, J i → g.C i) (x : ∀ i, g.C i)
    (e : ∀ᶠ i in g.U.f, Nonempty (IsoA ((F i).obj (X i)) (x i)))
    (k : Minute g.U (inputs g u X)) : Tendsto (g.cost x) g.U.f (𝓝 0) :=
  Tendsto.congr' (e.mono fun i a => congrArg (· / _) ((g.p i).iso a.some)) (h X k)

end Budget

section

variable {p : I → Film}
  {T : ∀ i, Fuse (fun _ : J i => (p i).C) (p i).C}

theorem Balanced.tender_haze [∀ i, Fintype (J i)] {m}
    (h : Balanced (haze U p) u m T)
    (X : ∀ i, J i → (p i).C) (x : ∀ i, (p i).C)
    (e : ∀ᶠ i in U.f, Nonempty (IsoA ((T i).obj (X i)) (x i))) :
    Tender U m (fun i j => (p i).ν (X i j) / u i j) (fun i => (p i).ν (x i)) := by
  rw [← haze.cost_eq U p x]
  exact h.tender_iso X x e

theorem Budget.tendsto_haze (h : Budget (haze U p) u T)
    (X : ∀ i, J i → (p i).C) (x : ∀ i, (p i).C)
    (e : ∀ᶠ i in U.f, Nonempty (IsoA ((T i).obj (X i)) (x i)))
    (k : Minute U (fun i j => (p i).ν (X i j) / u i j)) :
    Tendsto (fun i => (p i).ν (x i)) U.f (𝓝 0) := by
  rw [← haze.cost_eq U p x]
  exact h.tendsto X x e k

end

end OAI.NumberTheory.Langlands.LatticeModifications.PIT
