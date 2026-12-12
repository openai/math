module

public import OAI.NumberTheory.Vojta.Unbounded.Switch.BelyiChangeOfVariables
public import OAI.NumberTheory.Vojta.Unbounded.Switch.Compactness
import OAI.NumberTheory.Vojta.Unbounded.Switch.Evaluation

/-!
# The local chart estimate after change of variables

Transfer the valuative comparison of `j * e` with products
of coordinates of `z` to all places, up to an adèlic error.
-/

namespace OAI.NumberTheory.Vojta.Unbounded.Switch.Separated

open Stage OAI.NumberTheory.Vojta.Geometry OAI.NumberTheory.Transcendence.Arith Filter
open Real (log exp)

variable {I : Type} [Fintype I] {s : Stage} {x z : I → s.K} {J : Finset s.K} {e : s.K}

private lemma logs {F : Type} [Field F] [NumberField F] {a b : F}
    {v : Place F} {T : Finset I} {C : ℝ} {y : I → F}
    (ha : a ≠ 0) (hb : b ≠ 0) (h : v.abv (a * b) ≤ exp C * v.abv (∏ i ∈ T, y i)) :
    log (v.abv a) + log (v.abv b) ≤ C + ∑ i, log (max (v.abv (y i)) 1) := by
  rw [← Real.exp_le_exp, Real.exp_add, Real.exp_add, Real.exp_log (v.abv.pos ha),
    Real.exp_log (v.abv.pos hb), ← map_mul, Real.exp_sum]
  refine h.trans (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le)
  rw [map_prod]
  simp_rw [Real.exp_log (lt_of_lt_of_le zero_lt_one (le_max_right _ _))]
  exact (Finset.prod_le_prod₀ (fun _ _ => v.abv.nonneg _) (fun _ _ => le_max_left _ 1)).trans
    (Finset.prod_le_prod_of_subset_of_one_le₀ (Finset.subset_univ _)
      (fun _ _ => zero_le_one.trans (le_max_right ..))
      (fun _ _ _ => le_max_right ..))

private lemma one_coeff (h : Linkage x J z e) {j : s.K} (hj : j ∈ J) :
    ∃ C : Error, ∀ᶠ t in s.u, ∀ v : Place (s.F t),
      log (v.abv (s.ev j t)) + log (v.abv (s.ev e t)) ≤
        C v.base + ∑ i, log (max (v.abv (s.ev (z i) t)) 1) := by
  let f (C : Error) (w : s.Site) : Prop :=
    log (w.2.abv (s.ev j w.1)) + log (w.2.abv (s.ev e w.1)) ≤
      C w.2.base + ∑ i, log (max (w.2.abv (s.ev (z i) w.1)) 1)
  have hm : Monotone f := fun _ _ h _ hw => le_trans hw (add_le_add_left (h _) _)
  apply Spot.compact hm.directed_le
  intro p
  obtain ⟨T, hT⟩ := h.chart p.O p.rat
  obtain ⟨C, hC⟩ := (p.test (s.mk_ev _) (s.mk_ev _)).mp (hT j hj)
  refine ⟨C, ?_⟩
  filter_upwards [hC, p.proj.eventually (s.ev_mul j e), p.proj.eventually (s.ev_prod T z),
    p.proj.eventually (s.ev_ne_zero (h.coeff j hj)), p.proj.eventually (s.ev_ne_zero h.nonzero)]
    with w hw hw1 hw2 ha hb
  rw [hw1, hw2] at hw
  exact logs ha hb hw

public lemma chart_bound (h : Linkage x J z e) :
    ∃ C : Error, 0 ≤ C ∧ ∀ᶠ t in s.u, ∀ (v : Place (s.F t)), ∀ j ∈ J,
      log (v.abv (s.ev j t)) + log (v.abv (s.ev e t)) ≤
        C v.base + ∑ i, log (max (v.abv (s.ev (z i) t)) 1) := by
  choose c hc using fun j : J => one_coeff h j.property
  obtain ⟨C, hC⟩ := ((Set.finite_range c).insert 0).bddAbove
  refine ⟨C, hC (Set.mem_insert _ _), ?_⟩
  filter_upwards [eventually_all.mpr hc] with t ht v j hj
  have hle : c ⟨j, hj⟩ ≤ C := hC (.inr ⟨_, rfl⟩)
  exact (ht ⟨j, hj⟩ v).trans (add_le_add_left (hle _) _)

end OAI.NumberTheory.Vojta.Unbounded.Switch.Separated
