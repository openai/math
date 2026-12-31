module

public import OAI.NumberTheory.Langlands.MerUnits.Gamma

/-!
# Exponential monomials among meromorphic units

Sign convention: exponent r for a multiple of exp(-r·s), to suit conductor exponents.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Langlands.MerUnits

/-- A nonzero constant times exp(-r·s). -/
def HasExponent (f : MerUnits) (r : ℝ) : Prop :=
  ∃ c : ℂˣ, f = const c * expLinear (-r)

/-- Degree d monomial in q^(-s). -/
abbrev HasDegree (f : MerUnits) (q : ℕ) (d : ℤ) : Prop :=
  f.HasExponent (Real.log q * d)

/-- Degree of a monomial in q^(-s) (for q > 1), zero if not monomial. -/
def monDegree (f : MerUnits) (q : ℕ) : ℤ := by
  classical exact if h : ∃ d, f.HasDegree q d then h.choose else 0

variable {f g : MerUnits} {r t : ℝ} {q : ℕ} {d e : ℤ}

theorem hasExponent_expLinear (r : ℝ) : (expLinear (-r)).HasExponent r :=
  ⟨1, by rw [map_one, one_mul]⟩

theorem hasExponent_const (c : ℂˣ) : (const c).HasExponent 0 :=
  ⟨c, by simp⟩

theorem hasExponent_one : HasExponent 1 0 := by
  simpa using hasExponent_const 1

theorem HasExponent.mul (hf : f.HasExponent r) (hg : g.HasExponent t) :
    (f * g).HasExponent (r + t) := by
  obtain ⟨a, rfl⟩ := hf
  obtain ⟨b, rfl⟩ := hg
  refine ⟨a * b, ?_⟩
  rw [map_mul, Complex.ofReal_add, neg_add, expLinear_add, mul_mul_mul_comm]

theorem HasExponent.inv (hf : f.HasExponent r) : f⁻¹.HasExponent (-r) := by
  obtain ⟨a, rfl⟩ := hf
  refine ⟨a⁻¹, ?_⟩
  rw [map_inv, Complex.ofReal_neg, mul_inv, ← expLinear_neg]

theorem HasExponent.div (hf : f.HasExponent r) (hg : g.HasExponent t) :
    (f / g).HasExponent (r - t) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul hg.inv

theorem HasExponent.ord (hf : f.HasExponent r) (s : ℂ) : f.ord s = 0 := by
  obtain ⟨a, rfl⟩ := hf
  rw [ord_mul, ord_const, ord_expLinear, zero_add]

theorem HasExponent.ne_zero (hf : f.HasExponent r) (s : ℂ) : f s ≠ 0 :=
  (ord_eq_zero_iff _ _).mp (hf.ord s)

theorem HasExponent.apply_add (hf : f.HasExponent r) (s u : ℂ) :
    f (s + u) = f s * Complex.exp (-r * u) := by
  obtain ⟨a, rfl⟩ := hf
  simp only [const_mul_apply, expLinear_apply, mul_add, Complex.exp_add, mul_assoc]

theorem HasExponent.unique (hf : f.HasExponent r) (ht : f.HasExponent t) : r = t := by
  have h := mul_left_cancel₀ (hf.ne_zero 0)
    ((hf.apply_add 0 1).symm.trans (ht.apply_add 0 1))
  rw [mul_one, mul_one, ← Complex.ofReal_neg, ← Complex.ofReal_neg, ← Complex.ofReal_exp,
    ← Complex.ofReal_exp, Complex.ofReal_inj, Real.exp_eq_exp, neg_inj] at h
  exact h

theorem HasExponent.translate (hf : f.HasExponent r) (u : ℂ) :
    (f.translate u).HasExponent r := by
  refine ⟨Units.mk0 _ (hf.ne_zero u), ?_⟩
  ext s
  rw [const_mul_apply, expLinear_apply, translate_apply, add_comm, hf.apply_add]
  rfl

theorem HasExponent.reflect (hf : f.HasExponent r) (u : ℂ) :
    (f.reflect u).HasExponent (-r) := by
  refine ⟨Units.mk0 _ (hf.ne_zero u), ?_⟩
  ext s
  rw [const_mul_apply, expLinear_apply, reflect_apply, sub_eq_add_neg, hf.apply_add,
    Complex.ofReal_neg, neg_mul, mul_neg]
  simp

theorem hasExponent_prod {ι : Type*} {s : Finset ι} {f : ι → MerUnits} {r : ι → ℝ}
    (hf : ∀ i ∈ s, (f i).HasExponent (r i)) :
    (∏ i ∈ s, f i).HasExponent (∑ i ∈ s, r i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hasExponent_one
  | insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    rw [Finset.forall_mem_insert] at hf
    exact hf.1.mul (ih hf.2)

theorem HasDegree.unique (hf : f.HasDegree q d) (hg : f.HasDegree q e) (hq : 1 < q) :
    d = e := by
  have h := mul_left_cancel₀ (Real.log_pos (show 1 < (q : ℝ) by exact_mod_cast hq)).ne'
    (HasExponent.unique hf hg)
  exact_mod_cast h

theorem hasDegree_monDegree (hf : ∃ d, f.HasDegree q d) : f.HasDegree q (f.monDegree q) := by
  rw [monDegree, dite_eq_left hf]
  exact hf.choose_spec

theorem HasDegree.monDegree_eq (hf : f.HasDegree q d) (hq : 1 < q) : f.monDegree q = d :=
  (hasDegree_monDegree ⟨_, hf⟩).unique hf hq

theorem hasDegree_const (c : ℂˣ) : (const c).HasDegree q 0 := by
  simpa only [HasDegree, Int.cast_zero, mul_zero] using hasExponent_const c

theorem hasDegree_one : HasDegree 1 q 0 := by simpa using hasDegree_const (q := q) 1

theorem HasDegree.mul (hf : f.HasDegree q d) (hg : g.HasDegree q e) :
    (f * g).HasDegree q (d + e) := by
  rw [HasDegree, Int.cast_add, mul_add]
  exact HasExponent.mul hf hg

theorem HasDegree.inv (hf : f.HasDegree q d) : f⁻¹.HasDegree q (-d) := by
  rw [HasDegree, Int.cast_neg, mul_neg]
  exact HasExponent.inv hf

theorem HasDegree.div (hf : f.HasDegree q d) (hg : g.HasDegree q e) :
    (f / g).HasDegree q (d - e) := by
  rw [div_eq_mul_inv, sub_eq_add_neg]
  exact hf.mul hg.inv

theorem HasDegree.translate (hf : f.HasDegree q d) (u : ℂ) :
    (f.translate u).HasDegree q d :=
  HasExponent.translate hf u

theorem hasDegree_prod {ι : Type*} {s : Finset ι} {f : ι → MerUnits} {d : ι → ℤ}
    (hf : ∀ i ∈ s, (f i).HasDegree q (d i)) :
    (∏ i ∈ s, f i).HasDegree q (∑ i ∈ s, d i) := by
  rw [HasDegree, Int.cast_sum, Finset.mul_sum]
  exact hasExponent_prod hf

end OAI.NumberTheory.Langlands.MerUnits
