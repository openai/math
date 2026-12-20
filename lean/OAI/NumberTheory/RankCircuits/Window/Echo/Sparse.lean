module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import OAI.NumberTheory.RankCircuits.Window.Echo.Angle
public import Mathlib.NumberTheory.SumPrimeReciprocals
public import Mathlib.Analysis.Calculus.LocalExtr.Rolle

noncomputable section

@[expose] public section

namespace OAI.NumberTheory.RankCircuits.Window

open Filter MeasureTheory Real
open scoped Topology


namespace Echo

private def tag (A x : ℝ) : Bool := by
  classical
  exact decide (∃ u, 0 < u ∧ u < x ∧ sin u = A * cos u)

private lemma tag_sep {A B x y : ℝ} (hx : 0 ≤ x) (hy : y ≤ π) (hlt : x < y)
    (ht : tag A x = tag A y)
    (he : exp (A*x+B) * cos x = exp (A*y+B) * cos y) : False := by
  have hd (z : ℝ) : HasDerivAt (fun z => exp (A*z+B) * cos z)
      (exp (A*z+B) * (A * cos z - sin z)) z := by
    convert! ((((hasDerivAt_id' z).const_mul A).add_const B).exp.mul (hasDerivAt_cos z)) using 1
    ring
  obtain ⟨v, ⟨hv,hv'⟩, he'⟩ := exists_hasDerivAt_eq_zero hlt
    (fun z _ => (hd z).continuousAt.continuousWithinAt) he (fun z _ => hd z)
  have h₁ := (sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left (exp_ne_zero _))).symm
  simp only [tag, decide_eq_decide] at ht
  obtain ⟨u, hu, hu', h₂⟩ := ht.mpr ⟨v, hx.trans_lt hv, hv', h₁⟩
  have := sin_pos_of_pos_of_lt_pi (x := v-u) (by linarith) (by linarith)
  rw [sin_sub, h₁, h₂] at this
  linarith

private def coverWeight (A b : ℝ) (i : ℤ × ℤ × Bool) : ℝ :=
  ((|(i.1:ℝ)| + 1)/3)^(-(3:ℝ)/2) * (exp ((|A| * π - |b| * |(i.2.1:ℝ)|)/2) * 1)

private lemma summable_coverWeight {A b : ℝ} (hb : b ≠ 0) : Summable (coverWeight A b) := by
  have h₁ : Summable (fun k : ℤ => ((|(k:ℝ)| + 1)/3)^(-(3:ℝ)/2)) := by
    simp_rw [show ∀ k : ℝ, ((|k| + 1)/3)^(-(3:ℝ)/2) =
        (|k| + 1)^(-(3:ℝ)/2) / (3:ℝ)^(-(3:ℝ)/2) from
      fun _ => Real.div_rpow (by positivity) (by norm_num) _]
    apply Summable.div_const
    rw [summable_int_iff_summable_nat_and_neg]
    have := (summable_nat_add_iff 1).mpr
      (summable_nat_rpow.mpr (by norm_num : -(3:ℝ)/2 < -1))
    constructor <;> simpa using this
  have h₂ : Summable (fun k : ℤ => exp ((|A| * π - |b| * |(k:ℝ)|)/2)) := by
    have h : Summable (fun n : ℕ => exp ((|A| * π - |b| * n)/2)) := by
      have ht : exp (-|b| / 2) < 1 := exp_lt_one_iff.mpr (by linarith [abs_pos.mpr hb])
      refine ((summable_geometric_of_lt_one (exp_pos _).le ht).mul_left (exp (|A| * π/2))).congr ?_
      intro n
      rw [← exp_nat_mul, ← exp_add]
      ring_nf
    simpa [summable_int_iff_summable_nat_and_neg] using h
  have h₃ : Summable (fun _ : Bool => (1:ℝ)) := (hasSum_fintype _).summable
  have h₄ := h₂.mul_of_nonneg h₃ (fun _ => (exp_pos _).le) (fun _ => zero_le_one)
  have h₅ := h₁.mul_of_nonneg h₄
  apply h₅ <;> intro x <;> simp only [Pi.zero_apply] <;> positivity

private lemma exp_half (p : Nat.Primes) :
    exp (logp p / 2) = √(p.val:ℝ) := by
  rw [Real.exp_half, logp, exp_log (by exact_mod_cast p.property.pos)]

private lemma cover_le {A b x : ℝ} {p : Nat.Primes} {a m : ℤ} (t : Bool)
    (hx : x ∈ Set.Icc 0 π) (ha : 2 * √(p.val:ℝ) * cos x = a)
    (hm : logp p / 2 = A*x + b*m) :
    1 / (p.val:ℝ) ≤ coverWeight A b (a, m, t) := by
  let y := logp p / 2
  have hy : 0 ≤ y := by unfold y; linarith [logp_pos p]
  have h₁ : (|(a:ℝ)| + 1)/3 ≤ exp y := by
    have : |(a:ℝ)| ≤ 2 * exp y := by
      rw [← ha, ← exp_half, abs_mul, abs_of_pos (by positivity)]
      exact mul_le_of_le_one_right (by positivity) (abs_cos_le_one _)
    linarith [one_le_exp_iff.mpr hy]
  have h₂ : |b| * |(m:ℝ)| ≤ y + |A| * π := calc
    _ = |y - A*x| := by rw [← abs_mul]; congr 1; unfold y; linarith
    _ ≤ |y| + |A*x| := abs_sub _ _
    _ ≤ _ := by rw [abs_of_nonneg hy, abs_mul, abs_of_nonneg hx.1]; gcongr; exact hx.2
  simp only [coverWeight, mul_one]
  calc
    _ = exp (-logp p) := by rw [exp_neg, logp, exp_log, one_div]; exact_mod_cast p.property.pos
    _ = exp y ^ (-(3:ℝ)/2) * exp (-y/2) := by
      rw [← exp_mul, ← exp_add]; unfold y; ring_nf
    _ ≤ _ := mul_le_mul (Real.rpow_le_rpow_of_nonpos (by positivity) h₁ (by norm_num))
      (exp_le_exp.mpr (by linarith)) (by positivity) (by positivity)

def reciproc (p : Nat.Primes) : ℝ := 1 / (p.val:ℝ)

private lemma recip_nonneg (p : Nat.Primes) : 0 ≤ reciproc p := by unfold reciproc; positivity

private lemma resonant_sparse (S : Set Nat.Primes) (θ : Nat.Primes → ℝ)
    (ht : ∀ p ∈ S, TraceAngle p (θ p))
    {A b : ℝ} (hb : b ≠ 0)
    (hr : ∀ p ∈ S, ∃ m : ℤ, logp p / 2 = A * θ p + b*m) :
    Summable (S.indicator reciproc) := by
  choose a ha using fun p : S => (ht p p.property).integral
  choose m hm using fun p : S => hr p p.property
  have he (p : S) :
      exp (A * θ p + b * (m p : ℝ)) * cos (θ p) = (a p : ℝ)/2 := by
    rw [← hm, exp_half]
    linarith only [ha p]
  let f (p : S) := (a p, m p, tag A (θ p))
  have hf : Function.Injective f := by
    intro p q h
    simp only [f, Prod.mk.injEq] at h
    have hx := (ht p p.property).mem
    have hy := (ht q q.property).mem
    have he' := he p
    rw [h.1, h.2.1, ← he] at he'
    rcases lt_trichotomy (θ p) (θ q) with hlt|heq|hgt
    · exact (tag_sep hx.1 hy.2 hlt h.2.2 he').elim
    · have hlog := hm p
      rw [heq, h.2.1, ← hm] at hlog
      have hlog' : exp (logp p) = exp (logp q) := congrArg exp (by linarith only [hlog])
      rw [logp, logp, exp_log (by exact_mod_cast p.val.property.pos),
        exp_log (by exact_mod_cast q.val.property.pos)] at hlog'
      exact Subtype.ext (Subtype.ext (by exact_mod_cast hlog'))
    · exact (tag_sep hy.1 hx.2 hgt h.2.2.symm he'.symm).elim
  rw [← summable_subtype_iff_indicator]
  refine ((summable_coverWeight (A := A) hb).comp_injective hf).of_nonneg_of_le
    (fun p => recip_nonneg p) (fun p => ?_)
  exact cover_le (tag A (θ p)) (ht p p.property).mem (ha p) (hm p)

/-- Filter ignoring sets with summable reciprocal primes. -/
def abundant : Filter Nat.Primes where
  sets := {s | Summable (sᶜ.indicator reciproc)}
  univ_sets := by simp
  sets_of_superset := by
    intro s t hs h
    change Summable (sᶜ.indicator reciproc) at hs
    exact hs.of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p))
      (Set.indicator_le_indicator_of_subset (Set.compl_subset_compl.mpr h) recip_nonneg)
  inter_sets := by
    intro s t hs ht
    change Summable (sᶜ.indicator reciproc) at hs
    refine (hs.add ht).of_nonneg_of_le (Set.indicator_nonneg (fun p _ => recip_nonneg p)) ?_
    intro p
    by_cases h : p ∈ s <;> by_cases h' : p ∈ t <;>
      simp [Set.indicator, h, h', recip_nonneg]

instance : abundant.NeBot := by
  constructor
  intro h
  have : ∅ ∈ abundant := by rw [h]; trivial
  change Summable ((∅ : Set Nat.Primes)ᶜ.indicator reciproc) at this
  rw [Set.compl_empty, Set.indicator_univ] at this
  exact Nat.Primes.not_summable_one_div this

lemma abundant_le_cofinite : abundant ≤ cofinite := by
  intro s (hs : sᶜ.Finite)
  change Summable (sᶜ.indicator reciproc)
  exact summable_of_ne_finset_zero (s := hs.toFinset) (fun p h =>
    Set.indicator_of_notMem (mt hs.mem_toFinset.mpr h) _)

lemma no_resonance (θ : Nat.Primes → ℝ) {l β : ℝ} (hb : β ≠ 0) :
    ∀ᶠ p in abundant, TraceAngle p (θ p) →
      ∀ m : ℤ, β * logp p + l * (θ p / π) ≠ m := by
  apply resonant_sparse _ θ _ (A := -l / (π * 2 * β))
    (b := 1/(2*β)) (by simp [hb])
  · simp only [Set.mem_compl_iff, Set.mem_ofPred_eq]
    push Not
    rintro p ⟨_, m, hm⟩
    refine ⟨m, ?_⟩
    rw [← hm]
    field_simp; ring
  · intro p h
    exact (Classical.not_imp.mp h).1

end Echo

end OAI.NumberTheory.RankCircuits.Window
