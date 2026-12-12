module

public import OAI.NumberTheory.Transcendence.Arith.CFT.Hecke
public import Mathlib.Analysis.Meromorphic.NormalForm
public import Mathlib.NumberTheory.NumberField.InfinitePlace.TotallyRealComplex

/-! # Hecke L-functions — interface

Chosen as a meromorphic continuation of the Euler product (with fallback), unique
as meromorphic function in normal form; value at a pole defined to be zero.
`Thesis.LTheory` is the assembly node giving the continuation and its properties.
-/

@[expose] public section
noncomputable section

open Filter MeasureTheory Set NumberField
open scoped Classical Topology

namespace OAI.NumberTheory.Transcendence.Arith

universe u

variable {K : Type u} [Field K] [NumberField K]

namespace CFT.Hecke

variable (ψ : Hecke K) (S : Finset (FinPlace K))

/-- The inverse local Euler factor. Arithmetic-Frobenius normalization. -/
def eulerDen (v : FinPlace K) (s : ℂ) : ℂ :=
  1 - (ψ.euler v : ℂ) * (v.asIdeal.absNorm : ℂ) ^ (-s)

/-- Specification of the (S-imprimitive) L-function. -/
structure IsL (f : ℂ → ℂ) : Prop where
  nf : MeromorphicNFOn f univ
  euler : ∀ s : ℂ, 1 < s.re →
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (f s)

/-- Hecke L-function omitting primes in S. -/
def L : ℂ → ℂ :=
  if h : ∃ f, ψ.IsL S f then h.choose else 0

structure LProperties : Prop where
  isL (S : Finset (FinPlace K)) : ψ.IsL S (ψ.L S)
  excise (S : Finset (FinPlace K)) (s : ℂ) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s
  analytic (S : Finset (FinPlace K)) (s : ℂ) : (ψ = 1 → s ≠ 1) → AnalyticAt ℂ (ψ.L S) s
  ne (S : Finset (FinPlace K)) (s : ℂ) : 1 < s.re → ψ.L S s ≠ 0
  order (S : Finset (FinPlace K)) : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0
  ne_special [IsTotallyReal K] (n : ℤ) :
    n ≤ 0 → (∀ v, ψ.parity v = (-1)^(1-n)) → ψ.L ∅ n ≠ 0
  den_ne (v : FinPlace K) (s : ℂ) : s.re ≠ 0 → ψ.eulerDen v s ≠ 0

lemma eulerDen_zero (v) : ψ.eulerDen v 0 = 1 - (ψ.euler v : ℂ) := by
  simp [eulerDen]

lemma analyticAt_eulerDen (v : FinPlace K) (s : ℂ) : AnalyticAt ℂ (ψ.eulerDen v) s := by
  have h : (v.asIdeal.absNorm : ℂ) ≠ 0 := by
    exact_mod_cast (Ideal.absNorm_eq_zero_iff.not.mpr v.ne_bot)
  unfold eulerDen
  simp_rw [Complex.cpow_def_of_ne_zero h]
  fun_prop

lemma eulerDen_order_zero (v : FinPlace K) :
    meromorphicOrderAt (ψ.eulerDen v) 0 = if ψ.euler v = 1 then 1 else 0 := by
  have ha := ψ.analyticAt_eulerDen v 0
  split
  · next h =>
    have h0 : ψ.eulerDen v 0 = 0 := by simp [eulerDen_zero, h]
    have hq : 1 < v.asIdeal.absNorm := HeightOneSpectrum.one_lt_absNorm v
    have hq0 : (v.asIdeal.absNorm : ℂ) ≠ 0 := by exact_mod_cast (ne_zero_of_lt hq)
    have hd : HasDerivAt (ψ.eulerDen v) (Complex.log v.asIdeal.absNorm) 0 := by
      unfold eulerDen
      simp_rw [Complex.cpow_def_of_ne_zero hq0, h]
      simpa using ((((hasDerivAt_id' (0:ℂ)).neg).const_mul
        (Complex.log v.asIdeal.absNorm)).cexp.const_sub 1)
    have hd' : deriv (ψ.eulerDen v) 0 ≠ 0 := by
      rw [hd.deriv, ← Complex.ofReal_natCast, ← Complex.ofReal_log (by positivity)]
      exact_mod_cast (Real.log_pos (show 1 < (v.asIdeal.absNorm:ℝ) by exact_mod_cast hq)).ne'
    rw [ha.meromorphicOrderAt_eq, ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero h0 hd']
    simp
  · next h =>
    apply ha.meromorphicNFAt.meromorphicOrderAt_eq_zero_iff.mpr
    rw [eulerDen_zero]
    intro he
    exact h (Subtype.ext (sub_eq_zero.mp he).symm)
end CFT.Hecke

class Thesis.LTheory : Prop where
  properties : ∀ {K : Type u} [Field K] [NumberField K] (ψ : CFT.Hecke K), ψ.LProperties

namespace CFT.Hecke

variable [Thesis.LTheory.{u}] (ψ : Hecke K) (S : Finset (FinPlace K))

lemma L_properties : ψ.LProperties := Thesis.LTheory.properties _

lemma isL_L : ψ.IsL S (ψ.L S) := ψ.L_properties.isL S

lemma L_meromorphicNFOn : MeromorphicNFOn (ψ.L S) univ :=
  (ψ.isL_L S).nf

lemma L_meromorphicNFAt (s) : MeromorphicNFAt (ψ.L S) s :=
  ψ.L_meromorphicNFOn S (mem_univ _)

lemma L_meromorphicAt (s) : MeromorphicAt (ψ.L S) s :=
  (ψ.L_meromorphicNFAt S s).meromorphicAt

lemma L_meromorphicOn : MeromorphicOn (ψ.L S) univ :=
  fun s _ => ψ.L_meromorphicAt S s

lemma L_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => if v ∈ S then 1 else (ψ.eulerDen v s)⁻¹) (ψ.L S s) :=
  (ψ.isL_L S).euler s hs

lemma L_empty_hasProd {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun v => (ψ.eulerDen v s)⁻¹) (ψ.L ∅ s) := by
  simpa using ψ.L_hasProd ∅ hs

lemma L_excision (s) : ψ.L S s = ψ.L ∅ s * ∏ v ∈ S, ψ.eulerDen v s :=
  ψ.L_properties.excise S s

lemma L_excision_of_subset {S T : Finset (FinPlace K)} (h : S ⊆ T) (s) :
    ψ.L T s = ψ.L S s * ∏ v ∈ T \ S, ψ.eulerDen v s := by
  rw [L_excision ψ T, L_excision ψ S, mul_assoc, ← Finset.prod_sdiff h]
  ac_rfl

lemma L_analyticAt {s} (h : ψ = 1 → s ≠ 1) : AnalyticAt ℂ (ψ.L S) s :=
  ψ.L_properties.analytic S s h

lemma L_ne_zero {s : ℂ} (hs : 1 < s.re) : ψ.L S s ≠ 0 :=
  ψ.L_properties.ne S s hs

lemma L_order_one : meromorphicOrderAt (ψ.L S) 1 = if ψ = 1 then ((-1 : ℤ) : WithTop ℤ) else 0 :=
  ψ.L_properties.order S

lemma eulerDen_ne_zero (v) {s : ℂ} (hs : s.re ≠ 0) : ψ.eulerDen v s ≠ 0 :=
  ψ.L_properties.den_ne v s hs

lemma L_empty_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n ≤ 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L ∅ n ≠ 0 :=
  ψ.L_properties.ne_special n hn h

lemma L_neg_ne_zero [IsTotallyReal K] {n : ℤ} (hn : n < 0)
    (h : ∀ v, ψ.parity v = (-1)^(1-n)) : ψ.L S n ≠ 0 := by
  rw [L_excision]
  refine mul_ne_zero (ψ.L_empty_ne_zero hn.le h) ?_
  refine Finset.prod_ne_zero_iff.mpr fun v _ => ψ.eulerDen_ne_zero v ?_
  simpa using hn.ne

lemma L_empty_zero_ne_zero [IsTotallyReal K] (h : ∀ v, ψ.parity v = -1) :
    ψ.L ∅ 0 ≠ 0 := by
  simpa using ψ.L_empty_ne_zero (n := 0) le_rfl (by simpa using h)

lemma L_order_zero [IsTotallyReal K] (h : ∀ v, ψ.parity v = -1) :
    meromorphicOrderAt (ψ.L S) 0 = ∑ v ∈ S, if ψ.euler v = 1 then 1 else 0 := by
  have ho := (ψ.L_meromorphicNFAt ∅ 0).meromorphicOrderAt_eq_zero_iff.mpr
    (ψ.L_empty_zero_ne_zero h)
  have eq : ψ.L S = ψ.L ∅ * ∏ v ∈ S, ψ.eulerDen v := by
    ext s
    rw [ψ.L_excision S, Pi.mul_apply, Finset.prod_apply]
  have hm : ∀ v ∈ S, MeromorphicAt (ψ.eulerDen v) 0 :=
    fun v _ => (ψ.analyticAt_eulerDen v 0).meromorphicAt
  rw [eq, meromorphicOrderAt_mul (ψ.L_meromorphicAt ∅ 0) (.prod hm), ho,
    zero_add, meromorphicOrderAt_prod hm]
  simp_rw [eulerDen_order_zero]

end CFT.Hecke
end OAI.NumberTheory.Transcendence.Arith
