module

public import OAI.NumberTheory.Langlands.EulerData.LocalFactor
public import OAI.NumberTheory.Langlands.Place.WithInfinite
import OAI.NumberTheory.Langlands.LFunctionContinuation

/-!
# Comparing functional equations (Paper 6 pu:main)
-/

public section

namespace OAI.NumberTheory.Langlands.GlobalLanglandsGroup

open EulerData MerUnits

variable {F : Type} [Field F] [NumberField F]
  {D E : EulerData F} {ε η : ℂˣ}

lemma ord_completed_omit (h : D.HasContinuation)
    (S : Finset (FinPlace F)) (s : ℂ) :
    D.completed.ord s = (D.omit S).L.ord s +
      ∑ v ∈ Place.withInfinite S, (D.localFactor v).ord s := by
  rw [h.L_omit, ord_div, ← ord_prod, Place.prod_withInfinite,
    ord_completed, D.archFactor_eq_prod, ord_mul]
  simp only [localFactor_finite, localFactor_infinite]
  abel

/-- If the incomplete ratio has a gamma factorization, its summed order
is also read off from local factor ratios. -/
lemma compare_total (hD : D.HasContinuation) (hE : E.HasContinuation)
    (ord : ∀ s, D.completed.ord s = E.completed.ord (1 - s))
    (S : Finset (FinPlace F)) (γ : Place F → MerUnits)
    (hf : (D.omit S).L = reflect 1 (E.omit S).L * ∏ v ∈ Place.withInfinite S, γ v)
    (s : ℂ) :
    ∑ v ∈ Place.withInfinite S,
      (γ v * D.localFactor v / reflect 1 (E.localFactor v)).ord s = 0 := by
  have hs := ord s
  rw [ord_completed_omit hD S, ord_completed_omit hE S, hf, ord_mul, ord_reflect, ord_prod,
    add_assoc, add_right_inj] at hs
  simp only [ord_div, ord_mul, ord_reflect, Finset.sum_sub_distrib, Finset.sum_add_distrib, hs,
    sub_self]

lemma ord_bar (h : D.HasContinuation) (g : D.HasFE ε) (s : ℂ) :
    D.completed.ord s = D.bar.completed.ord (1 - s) := by
  simpa [h.completed_bar] using g.ord s

open scoped ComplexConjugate in
lemma norm_ratio (d : D.HasFE ε) (e : E.HasFE η) (s : ℂ) :
    ‖(D.completed / E.completed) s‖ = ‖(D.completed / E.completed) (1 - conj s)‖ := by
  let r := D.completed / E.completed
  have h : r = MerUnits.const (ε / η) * (r.reflect 1).conjugate := by
    unfold r
    conv_lhs => rw [d.eq_mer, e.eq_mer]
    rw [map_div, map_div, map_div, div_mul_div_comm]
  simpa [r, -map_div, d.norm_eq_one, e.norm_eq_one] using congrArg (fun f ↦ ‖f s‖) h

/-- Recover the global conductor once both sides satisfy a functional equation and
roots and shifts agree. -/
lemma conductor_eq (h : D.HasContinuation) (d : D.HasFE ε) (e : E.HasFE η)
    (hr : D.roots = E.roots) (hs : D.shifts = E.shifts) :
    D.conductor = E.conductor := by
  have h1 : D.completed / E.completed = D.conductorFactor / E.conductorFactor := by
    rw [completed, completed, h.L_eq_of_roots hr, archFactor, archFactor, hs,
      mul_div_mul_right_eq_div, mul_div_mul_right_eq_div]
  have eval (s : ℂ) : ‖(D.completed / E.completed) s‖ =
      D.conductor ^ (s.re / 2) / E.conductor ^ (s.re / 2) := by
    rw [h1, MerUnits.div_apply _ (E.conductorFactor_ne_zero s), norm_div,
      norm_conductorFactor, norm_conductorFactor]
  have z := norm_ratio d e 1
  rw [eval, eval, map_one, sub_self, Complex.zero_re, zero_div, Real.rpow_zero, Real.rpow_zero,
    div_one, Complex.one_re, ← Real.sqrt_eq_rpow, ← Real.sqrt_eq_rpow] at z
  have eq := (div_eq_one_iff_eq (Real.sqrt_pos.mpr E.conductor_pos).ne').mp z
  rw [← Real.sq_sqrt D.conductor_pos.le, ← Real.sq_sqrt E.conductor_pos.le, eq]

lemma roots_of_ord {q : ℕ} (hq : 1 < q) {a b : Multiset ℂ}
    (na : 0 ∉ a) (nb : 0 ∉ b)
    (e : ∀ s, (ofRoots q a).ord s = (ofRoots q b).ord s) : a = b := by
  refine Multiset.ext.mpr fun x ↦ ?_
  rcases eq_or_ne x 0 with rfl|hx
  · rw [Multiset.count_eq_zero.mpr na, Multiset.count_eq_zero.mpr nb]
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (zero_lt_one.trans hq).ne'
  have nlog : Complex.log q ≠ 0 := by
    intro h
    have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne'
    exact hq1 (by rw [← Complex.exp_log hq0, h, Complex.exp_zero])
  have z := e (Complex.log x / Complex.log q)
  rw [ord_ofRoots hq, ord_ofRoots hq, Complex.cpow_def_of_ne_zero hq0,
    mul_div_cancel₀ _ nlog, Complex.exp_log hx, neg_inj] at z
  exact Nat.cast_injective z

/-- For tempered finite factors, their ratio divisor sees the entire root list. -/
lemma roots_of_profile {q : ℕ} (hq : 1 < q) {a a' b b' : Multiset ℂ}
    (na : 0 ∉ a) (nb : 0 ∉ b)
    (ha : ∀ x ∈ a, ‖x‖ ≤ 1) (ha' : ∀ x ∈ a', ‖x‖ ≤ 1)
    (hb : ∀ x ∈ b, ‖x‖ ≤ 1) (hb' : ∀ x ∈ b', ‖x‖ ≤ 1)
    (e : ∀ s, (ofRoots q a').ord (1 - s) - (ofRoots q a).ord s =
      (ofRoots q b').ord (1 - s) - (ofRoots q b).ord s) :
    a = b := by
  have z {m : Multiset ℂ} (hm : ∀ x ∈ m, ‖x‖ ≤ 1) {s : ℂ} (hs : 0 < s.re) :
      (ofRoots q m).ord s = 0 :=
    ord_ofRoots_eq_zero hq fun x h ↦ (hm x h).trans_lt (Real.one_lt_rpow (by exact_mod_cast hq) hs)
  refine roots_of_ord hq na nb fun s ↦ ?_
  rcases lt_or_ge 0 s.re with hs | hs
  · rw [z ha hs, z hb hs]
  · have hp : 0 < (1 - s).re := sub_pos.mpr (hs.trans_lt zero_lt_one)
    specialize e s
    rwa [z ha' hp, z hb' hp, sub_right_inj] at e

end OAI.NumberTheory.Langlands.GlobalLanglandsGroup
