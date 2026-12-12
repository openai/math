module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.FiniteChartFamily
public import OAI.NumberTheory.Vojta.Unbounded.Switch.Compactness
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation
import OAI.NumberTheory.Vojta.Geometry.ArithmeticJacobian.Ramification
import OAI.NumberTheory.Vojta.Unbounded.Switch.LocalSteps

/-!
# Local comparison to generated expressions

Pay for a chart using a generated expression, up to slack (eventually
covering any fixed adèlic bound). We will pay one step for the generated
expression at every active place. To make this work:
* pay with slack at small steps;
* pay with the chart's charge where it has one;
* otherwise, detect that some test is a nonunit but the chart's entries
  are all units; use the *strict* clause in the valuative comparison.
  This extra margin pays the step.

More precisely, at a spot (ultrafilter on places) choose a generated
expression by valuative domination. All the comparisons below are
eventual, at this spot.

* Weak valuative comparisons are true up to slack, and strict ones
  are true strictly. Unit behavior at places thus gives unit behavior
  at the valuation, while any valuative unit has log absolute value
  within slack.
* Compare the chart's logarithmic Jacobian with the chosen expression,
  allowing twice the slack. Then we can also include the step penalty
  as guaranteed by the activity condition, using one of the three
  methods above: in the third case one has chart units (thus valuative
  units), and some test has log absolute value at least one step away
  from zero (thus outside slack, thus valuative nonunit).

Finally by compactness just finitely many expressions suffice.
-/

noncomputable section

open OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
open Stage

variable {s : Stage} {I A : Type} (m : Menu s I A)

@[expose] public section

def loc (x : s.K) (i) (v : Place (s.F i)) :=
  Real.log (v.abv (s.ev x i))

def Menu.Active (c : s.ι → Error) (i) (v : Place (s.F i)) : Prop :=
  ArithmeticJacobian.step v ≤ c i v.base ∨ ∃ t ∈ m.tests, ArithmeticJacobian.step v ≤ |loc t i v|

end

section Spot
variable (p : Spot s)

private lemma eventually_lt {x y : s.K}
    (h : p.O.valuation x < p.O.valuation y) :
    ∀ᶠ z in p.l.toFilter, z.2.abv (s.ev x z.1) < z.2.abv (s.ev y z.1) := by
  by_contra hh
  apply h.not_ge
  refine (p.test (s.mk_ev y) (s.mk_ev x)).mpr ⟨0, ?_⟩
  simpa using Ultrafilter.frequently_iff_eventually.mp (not_eventually.mp hh)

variable {c : s.ι → Error} (hc : Tendsto c s.u atTop)

include hc

private lemma eventually_loc_le {x y : s.K} (hx : x ≠ 0)
    (h : p.O.valuation x ≤ p.O.valuation y) :
    ∀ᶠ z in p.l.toFilter, loc x z.1 z.2 ≤ c z.1 z.2.base + loc y z.1 z.2 := by
  have hy : y ≠ 0 := by
    rintro rfl
    exact hx (by simpa using h)
  obtain ⟨C, hC⟩ := (p.test (s.mk_ev x) (s.mk_ev y)).mp h
  filter_upwards [hC, p.proj.eventually (tendsto_atTop.mp hc C),
    p.proj.eventually (s.ev_ne_zero hx), p.proj.eventually (s.ev_ne_zero hy)]
    with z hz hc' hx' hy'
  have H := Real.log_le_log (z.2.abv.pos hx') hz
  rw [Real.log_mul (Real.exp_pos _).ne' (z.2.abv.pos hy').ne', Real.log_exp] at H
  exact H.trans (add_le_add_left (hc' _) _)

private lemma eventually_unit {t : s.K} (ht : t ≠ 0) :
    ∀ᶠ z in p.l.toFilter,
      (p.O.valuation t = 1 → |loc t z.1 z.2| ≤ c z.1 z.2.base) ∧
      (z.2.abv (s.ev t z.1) = 1 → p.O.valuation t = 1) := by
  rw [← p.O.valuation.map_one]
  rcases lt_trichotomy (p.O.valuation t) (p.O.valuation 1) with h|h|h
  · filter_upwards [eventually_lt p h, p.proj.eventually s.ev_one] with z hz he
    rw [he, map_one] at hz
    exact ⟨(h.ne · |>.elim), (hz.ne · |>.elim)⟩
  · filter_upwards [eventually_loc_le p hc ht h.le,
      eventually_loc_le p hc one_ne_zero h.ge, p.proj.eventually s.ev_one]
      with z h1 h2 he
    have hl : loc 1 z.1 z.2 = 0 := by simp [loc, he]
    exact ⟨fun _ => abs_le.mpr (by constructor <;> linarith only [hl, h1, h2]), fun _ => h⟩
  · filter_upwards [eventually_lt p h, p.proj.eventually s.ev_one] with z hz he
    rw [he, map_one] at hz
    exact ⟨(h.ne' · |>.elim), (hz.ne' · |>.elim)⟩

private lemma eventually_pay (a : A) {x j : s.K} (hx : x ≠ 0)
    (hle : p.O.valuation x ≤ p.O.valuation j)
    (hlt : (∀ i, p.O.valuation (m.f a i) = 1) →
      (∃ t ∈ m.tests, t ≠ 0 ∧ p.O.valuation t ≠ 1) → p.O.valuation x < p.O.valuation j) :
    ∀ᶠ z in p.l.toFilter, m.Active c z.1 z.2 →
      loc x z.1 z.2 - ArithmeticJacobian.penalty z.2 (fun k => s.ev (m.f a k) z.1) ≤
        loc j z.1 z.2 - ArithmeticJacobian.step z.2 + 2 * c z.1 z.2.base := by
  have strict :
      ∀ᶠ z in p.l.toFilter, p.O.valuation x < p.O.valuation j →
        loc x z.1 z.2 + ArithmeticJacobian.step z.2 ≤ loc j z.1 z.2 := by
    by_cases h : p.O.valuation x < p.O.valuation j
    · filter_upwards [eventually_lt p h, p.proj.eventually (s.ev_ne_zero hx)] with z hz hx' _
      exact log_add_step_le hx' hz
    · simp only [h, IsEmpty.forall_iff, eventually_true]
  filter_upwards [eventually_loc_le p hc hx hle, strict,
    p.proj.eventually (tendsto_atTop.mp hc 0),
    m.tests.eventually_all.mpr (fun _ ht => eventually_unit p hc (m.nonzero ht))]
    with z coarse gap hc' units active
  have hc0 : 0 ≤ c z.1 z.2.base := hc' _
  unfold ArithmeticJacobian.penalty
  split
  case isFalse => linarith only [hc0, coarse]
  rename_i hf
  by_cases small : ArithmeticJacobian.step z.2 ≤ c z.1 z.2.base
  · linarith only [coarse, small]
  obtain ⟨t, ht, ht'⟩ := active.resolve_left small
  have h := gap (hlt (fun i => (units _ (m.mem_f a i)).2 (hf i))
    ⟨t, ht, m.nonzero ht, fun he => small (ht'.trans ((units t ht).1 he))⟩)
  linarith only [h, hc0]

public lemma Menu.exists_comparison (hd : ValuativeDominationCriterion)
    [Fintype I] [DecidableEq I] [Finite A] :
    ∃ J : Finset s.K, (∀ j ∈ J, ∃ l, Generated m.x j l) ∧
      ∀ᶠ i in s.u, ∀ v : Place (s.F i), ∃ j ∈ J, ∀ a, m.Active c i v →
        loc m.scale i v + m.score i v a ≤ loc j i v - ArithmeticJacobian.step v + 2 * c i v.base := by
  classical
  let P j (z : s.Site) (a : A) := m.Active c z.1 z.2 →
    loc m.scale z.1 z.2 + m.score z.1 z.2 a ≤
      loc j z.1 z.2 - ArithmeticJacobian.step z.2 + 2 * c z.1 z.2.base
  let W : Set s.K := {j | ∃ l, Generated m.x j l}
  let f (B : Finset W) (z : s.Site) := ∃ j ∈ B, ∀ a, P j.val z a
  have mono : Monotone f := by
    rintro B B' h z ⟨j, hj, h'⟩
    exact ⟨j, h hj, h'⟩
  have spot (p : Spot s) : ∃ B, ∀ᶠ z in p.l.toFilter, f B z := by
    obtain ⟨j, l, gen, h⟩ := hd p.O p.rat m.x m.ℓ m.norm m.tests m.rational
    suffices ∀ᶠ z in p.l.toFilter, ∀ a, P j z a from
      ⟨{⟨j, l, gen⟩}, this.mono fun z hz => ⟨_, Finset.mem_singleton_self _, hz⟩⟩
    refine eventually_all.mpr fun a => ?_
    specialize h (m.f a) (m.mem_f a)
    rw [m.jac] at h
    have hx := mul_ne_zero (m.nonzero m.mem_scale) (m.nonzero (m.mem_J a))
    filter_upwards [eventually_pay m p hc a hx h.1 h.2,
      p.proj.eventually (s.ev_mul m.scale (m.J a)), p.proj.eventually (s.ev_ne_zero hx)]
      with z hz he hn active
    rw [score, ← add_sub_assoc]
    have heq := congrArg z.2.abv he
    rw [map_mul] at heq
    have hne := (mul_ne_zero_iff.mp (heq ▸ (z.2.abv.pos hn).ne'))
    rw [loc, ← Real.log_mul hne.1 hne.2, ← heq]
    exact hz active
  obtain ⟨B, hB⟩ := Spot.compact mono.directed_le spot
  refine ⟨B.image Subtype.val, ?_, ?_⟩
  · intro j hj
    obtain ⟨w, -, rfl⟩ := Finset.mem_image.mp hj
    exact w.property
  · filter_upwards [hB] with i hi v
    obtain ⟨w, hw, h⟩ := hi v
    exact ⟨_, Finset.mem_image_of_mem _ hw, h⟩

end Spot
end OAI.NumberTheory.Vojta.Unbounded.Switch.RationalCharts
