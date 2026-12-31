module

public import OAI.NumberTheory.Langlands.RS.Poisson.LaplaceSplit
public import OAI.NumberTheory.Langlands.MerRegular
import OAI.Analysis.Langlands.LaplaceVerticalStrips
import Mathlib.Analysis.Complex.CauchyIntegral

/-!
# Meromorphic continuation from Poisson symmetry
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.RS

open Filter Complex

namespace Poisson

open Analysis.Langlands

variable {f g : ℝ → ℂ} {c a b : ℂ}

private lemma tail_analytic (hf : Far f) (s : ℂ) :
    AnalyticAt ℂ (laplace (tail f)) s := by
  have ht := tail_integrable hf
  have hd : Differentiable ℂ (laplace (tail f)) :=
    fun z => (hasDerivAt_laplace (Eventually.of_forall ht)).differentiableAt
  exact hd.analyticAt s

private lemma order_add {u v : Mer} {s : ℂ} {r : WithTop ℤ}
    (hu : r ≤ meromorphicOrderAt u s) (hv : r ≤ meromorphicOrderAt v s) :
    r ≤ meromorphicOrderAt (u + v : Mer) s := by
  rw [meromorphicOrderAt_congr (Mer.eventuallyEq_add _ _ _)]
  exact (le_min hu hv).trans (meromorphicOrderAt_add (u.meromorphic s) (v.meromorphic s))

private def lin (c : ℂ) : Mer :=
  Mer.ofEntire (fun s => s+c) (fun _ => analyticAt_id.add analyticAt_const)

/-- Large positive part, with the corresponding fraction. -/
private def pos (hf : Far f) (c a : ℂ) : Mer :=
  Mer.ofEntire _ (tail_analytic hf) + Mer.const (-a) / lin c

private lemma pos_eval (hf : Far f) (a) {s : ℂ} (h : s+c ≠ 0) :
    pos hf c a ∈ Mer.Reg s ∧ pos hf c a s = laplace (tail f) s + -a / (s+c) := by
  let u := Mer.ofEntire _ (tail_analytic hf)
  have hu : u ∈ Mer.Reg s := tail_analytic hf s
  have hl : lin c s ≠ 0 := h
  have hv : Mer.const (-a) / lin c ∈ Mer.Reg s :=
    Mer.div_mem_Reg (Mer.mem_Reg.mpr analyticAt_const) hl
  refine ⟨(Mer.Reg s).add_mem hu hv, ?_⟩
  rw [pos, Mer.add_apply_reg hu hv, Mer.div_apply _ hl]
  rfl

private lemma pos_order (hf : Far f) (c a s) :
    -1 ≤ meromorphicOrderAt (pos hf c a) s ∧
      (pos hf c a ∉ Mer.Reg s ↔ s = -c ∧ a ≠ 0) := by
  by_cases h : s = -c
  · have hl : meromorphicOrderAt (lin c) s = 1 := by
      have e : (lin c : ℂ → ℂ) = fun t => t-s := by
        funext t
        change t+c = t-s
        linear_combination h
      rw [e, meromorphicOrderAt_id_sub_const]
    have hu : Mer.ofEntire _ (tail_analytic hf) ∈ Mer.Reg s := tail_analytic hf s
    have hv : meromorphicOrderAt (Mer.const (-a) / lin c : Mer) s =
        meromorphicOrderAt (fun _ => -a) s - 1 := by
      rw [meromorphicOrderAt_congr (Mer.eventuallyEq_div _ _ _)]
      change meromorphicOrderAt ((Mer.const (-a) : ℂ → ℂ) / (lin c : ℂ → ℂ)) s = _
      rw [meromorphicOrderAt_div ((Mer.const _).meromorphic _) ((lin _).meromorphic _), hl]
      rfl
    refine ⟨order_add ((by decide : (-1 : WithTop ℤ) ≤ 0).trans
      (Mer.mem_Reg_iff.mp hu)) ?_, ?_⟩
    · rw [hv, meromorphicOrderAt_const]
      split <;> simp
    · rw [pos, add_mem_cancel_left hu, Mer.mem_Reg_iff, hv, meromorphicOrderAt_const]
      by_cases ha : a = 0 <;> simp [ha, h]
      decide
  · have hu := (pos_eval hf a (mt eq_neg_of_add_eq_zero_left h)).1
    exact ⟨(by decide : (-1 : WithTop ℤ) ≤ 0).trans (Mer.mem_Reg_iff.mp hu),
      by simp [hu, h]⟩

private def contn (hf : Far f) (hg : Far g) (c a b : ℂ) : Mer :=
  pos hf c a + Mer.reflect 1 (pos hg (-c) b)

private lemma contn_rule (hf : Far f) (hg : Far g) (h : Symmetry f g c a b) :
    ∀ᶠ s in comap re atTop, contn hf hg c a b ∈ Mer.Reg s ∧
      contn hf hg c a b s = laplace f s := by
  filter_upwards [tendsto_comap.eventually (eventually_gt_atTop (1-c.re))] with s hs
  change 1-c.re < s.re at hs
  have hp : 1 < (s+c).re := by rw [add_re]; linarith
  have h₁ : s+c ≠ 0 := by intro e; rw [e, zero_re] at hp; linarith
  have h₂ : 1-s+ -c ≠ 0 := by
    intro e
    have := congrArg re e
    simp only [add_re, sub_re, neg_re, one_re, zero_re] at this
    linarith
  obtain ⟨rf,ef⟩ := pos_eval hf a h₁
  obtain ⟨rg,eg⟩ := pos_eval hg b h₂
  rw [← Mer.reflect_mem_Reg] at rg
  refine ⟨(Mer.Reg s).add_mem rf rg, ?_⟩
  rw [contn, Mer.add_apply_reg rf rg, Mer.reflect_apply, ef, eg,
    laplace_split hf hg h s hp, show 1-s+ -c = -(s+(c-1)) by ring, neg_div_neg_eq]
  ring

/-- Poisson symmetry yields continuation and reflection. Simple poles
at `-c` (resp. `1-c`) iff `a ≠ 0` (resp. `b ≠ 0`); no others. -/
public theorem continuation (hf : Far f) (hg : Far g) (h : Symmetry f g c a b) :
    ∃ Z : Mer,
      (∀ᶠ s in comap re atTop, Z ∈ Mer.Reg s ∧ Z s = laplace f s) ∧
      (∀ᶠ s in comap re atTop, Mer.reflect 1 Z ∈ Mer.Reg s ∧
        Mer.reflect 1 Z s = laplace g s) ∧
      (∀ s, -1 ≤ meromorphicOrderAt Z s) ∧
      ∀ s, Z ∉ Mer.Reg s ↔ (s = -c ∧ a ≠ 0) ∨ (s = 1-c ∧ b ≠ 0) := by
  refine ⟨contn hf hg c a b, contn_rule hf hg h, ?_, ?_, ?_⟩
  · have e : Mer.reflect 1 (contn hf hg c a b) = contn hg hf (-c) b a := by
      simp [contn, add_comm]
    simp only [e]
    exact contn_rule hg hf h.dual
  · intro s
    apply order_add (pos_order ..).1
    rw [Mer.meromorphicOrderAt_reflect]
    exact (pos_order ..).1
  · intro s
    have hf' := (pos_order hf c a s).2
    have hg' := (pos_order hg (-c) b (1-s)).2
    rw [← Mer.reflect_mem_Reg, neg_neg, sub_eq_iff_eq_add', eq_comm, ← eq_sub_iff_add_eq] at hg'
    unfold contn
    by_cases h : s = -c
    · have ne : s ≠ 1-c := by
        intro e
        exact one_ne_zero (α := ℂ) (by linear_combination h - e)
      have r := not_not.mp (mt hg'.mp fun q => ne q.1)
      rw [add_mem_cancel_right r, hf']
      simp [ne]
    · have r := not_not.mp (mt hf'.mp fun q => h q.1)
      rw [add_mem_cancel_left r, hg']
      simp [h]

end Poisson

end OAI.NumberTheory.Langlands.RS
