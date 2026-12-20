module

public import OAI.NumberTheory.ShaAV.PV.Forms
import Mathlib.RingTheory.Finiteness.Ideal
import Mathlib.RingTheory.Nullstellensatz
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Basepoint ideals on a classical projective variety

We use a projective Nullstellensatz in the ring of forms.  We take forms in
the concrete sense of polynomial functions on normalized points; their
degree is a predicate rather than part of the function type.
-/

public section
set_option autoImplicit false

open MvPolynomial Filter

namespace SAV.PV

variable (X : PV) (R : ℕ → Submodule ℂ (X → ℂ))

/-- Homogeneous ideal lifted to the ambient polynomial ring. -/
private noncomputable def liftIdeal : Ideal (MvPolynomial X.ι ℂ) :=
  Ideal.span {P | ∃ n, IsHomogeneous P n ∧ X.ev P ∈ R n}

private theorem of_mem_liftIdeal
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (h : P ∈ liftIdeal X R) : X.ev P ∈ R d := by
  rw [← homogeneousComponent_eq_self hP]
  clear hP
  unfold liftIdeal Ideal.span at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add, map_add]
      exact (R d).add_mem h k
  | smul_mem A B h =>
      obtain ⟨m, hB, h⟩ := h
      rw [smul_eq_mul, mul_comm, ← sum_homogeneousComponent A, Finset.mul_sum, map_sum, map_sum]
      apply Submodule.sum_mem
      intro n _
      have hA := homogeneousComponent_isHomogeneous n A
      rw [homogeneousComponent_of_mem (hB.mul hA)]
      split
      · subst d
        rw [map_mul]
        exact hmul m n (Submodule.mul_mem_mul h ⟨_, hA, rfl⟩)
      · simp

private theorem radical_liftIdeal
    {d : ℕ} (hd : 0 < d) {P : MvPolynomial X.ι ℂ} (hP : IsHomogeneous P d)
    (hbase : ∀ x, X.ev P x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    P ∈ (liftIdeal X R).radical := by
  rw [← vanishingIdeal_zeroLocus_eq_radical (K := ℂ)]
  intro u hu
  rw [aeval_eq_eval]
  by_cases hz : u = 0
  · subst u
    simpa [zero_pow hd.ne'] using hP.eval_smul 0 0
  have hub {m : ℕ} {Q : MvPolynomial X.ι ℂ} (hQ : IsHomogeneous Q m)
      (h : X.ev Q ∈ R m) : eval u Q = 0 := by
    rw [← aeval_eq_eval]
    exact hu Q (Ideal.subset_span ⟨_, hQ, h⟩)
  obtain ⟨x, c, hx⟩ : ∃ (x : X) (c : ℂ), u = c • X.coord x := by
    apply X.cut_smul hz
    intro m Q hQ h
    apply hub hQ
    have he : X.ev Q = 0 := funext fun y ↦ by rw [ev_apply, h]; rfl
    rw [he]
    exact (R m).zero_mem
  rw [hx, hP.eval_smul]
  by_contra hn
  have hnx : X.ev P x ≠ 0 := by
    rw [ev_apply]
    exact (mul_ne_zero_iff.mp hn).2
  obtain ⟨m, _, h, hform, hne⟩ := hbase x hnx
  obtain ⟨Q, hQ, rfl⟩ := X.mem_forms.mp hform
  have hc : c ≠ 0 := by
    rintro rfl
    exact hz (by simpa using hx)
  have hzQ := hub hQ h
  rw [hx, hQ.eval_smul] at hzQ
  rw [ev_apply] at hne
  exact mul_ne_zero (pow_ne_zero _ hc) hne hzQ

private theorem eventually_radical_pow :
    ∀ᶠ k : ℕ in atTop, (liftIdeal X R).radical ^ k ≤ liftIdeal X R := by
  obtain ⟨n, hn⟩ := (liftIdeal X R).exists_radical_pow_le_of_fg
    (IsNoetherian.noetherian _)
  exact (eventually_ge_atTop n).mono fun _ h ↦ (Ideal.pow_le_pow_right h).trans hn

/-- In a graded module of scalar functions over forms, membership of a
positive-degree form up to taking powers can be checked by basepoints. -/
theorem eventually_pow_mem
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    {d : ℕ} (hd : 0 < d) {f : X → ℂ} (hf : f ∈ X.forms d)
    (hbase : ∀ x, f x ≠ 0 → ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, f ^ k ∈ R (d * k) := by
  obtain ⟨P, hP, rfl⟩ := X.mem_forms.mp hf
  have h := radical_liftIdeal X R hd hP hbase
  refine (eventually_radical_pow X R).mono fun k hk ↦ ?_
  rw [← map_pow]
  exact of_mem_liftIdeal X R hmul (hP.pow k) (hk (Ideal.pow_mem_pow h k))

/-- If there are no basepoints, the graded module contains all forms in
sufficiently high degrees. -/
theorem eventually_forms_le
    (hmul : ∀ m n, R m * X.forms n ≤ R (m + n))
    (hbase : ∀ x, ∃ m g, g ∈ R m ∧ g ∈ X.forms m ∧ g x ≠ 0) :
    ∀ᶠ k : ℕ in atTop, X.forms k ≤ R k := by
  have h : ∀ k : ℕ, ∀ P ∈ homogeneousSubmodule X.ι ℂ 1 ^ k,
      P ∈ (liftIdeal X R).radical ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
        rw [pow_succ, pow_succ]
        intro P hP
        refine Submodule.mul_induction_on hP ?_ (fun _ _ ↦ Ideal.add_mem _)
        intro A hA B hB
        exact Ideal.mul_mem_mul (ih A hA)
          (radical_liftIdeal X R Nat.one_pos hB fun x _ ↦ hbase x)
  simp only [homogeneousSubmodule_one_pow] at h
  refine (eventually_radical_pow X R).mono ?_
  rintro k hk _ ⟨P, hP, rfl⟩
  exact of_mem_liftIdeal X R hmul hP (hk (h k P hP))

/-- A basepoint-free vector space of forms generates sufficiently high degrees. -/
theorem eventually_mul_forms_eq
    {d : ℕ} (V : Submodule ℂ (X → ℂ)) (hV : V ≤ X.forms d)
    (hbase : ∀ x, ∃ f ∈ V, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop, V * X.forms n = X.forms (d + n) := by
  let J := fun k ↦ if d ≤ k then V * X.forms (k - d) else 0
  have h : ∀ᶠ k : ℕ in atTop, X.forms k ≤ J k := by
    apply X.eventually_forms_le J
    · intro m n
      by_cases h : d ≤ m
      · have h' : d ≤ m + n := by omega
        simp only [J, if_pos h, if_pos h', mul_assoc, forms_mul,
          show m + n - d = m - d + n by omega, le_refl]
      · simp [J, h]
    · intro x
      obtain ⟨f, hf, hfx⟩ := hbase x
      exact ⟨d, f, by simpa [J, forms_zero] using hf, hV hf, hfx⟩
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine (eventually_ge_atTop k).mono fun n hn ↦ le_antisymm ?_ ?_
  · rw [← forms_mul]
    gcongr
  · simpa [J] using hk (d + n) (by omega)

open scoped Pointwise in
theorem eventually_span_eq
    {d : ℕ} (s : Set (X → ℂ)) (hs : ∀ f ∈ s, f ∈ X.forms d)
    (hbase : ∀ x, ∃ f ∈ s, f x ≠ 0) :
    ∀ᶠ n : ℕ in atTop,
      Submodule.span ℂ {h | ∃ f ∈ s, ∃ g ∈ X.forms n, h = f * g} =
      X.forms (d + n) := by
  have hs' : Submodule.span ℂ s ≤ X.forms d :=
    Submodule.span_le.mpr fun f hf ↦ hs f hf
  have hb : ∀ x, ∃ f ∈ Submodule.span ℂ s, f x ≠ 0 := by
    intro x
    obtain ⟨f, hf, hfx⟩ := hbase x
    exact ⟨f, Submodule.subset_span hf, hfx⟩
  refine (X.eventually_mul_forms_eq _ hs' hb).mono ?_
  intro n hn
  have : {h | ∃ f ∈ s, ∃ g ∈ X.forms n, h = f * g} = s * (X.forms n : Set (X → ℂ)) := by
    ext h
    simp only [Set.mem_setOf_eq, Set.mem_mul, SetLike.mem_coe]
    simp [eq_comm]
  rw [this, ← Submodule.span_mul_span, Submodule.span_eq, hn]

end SAV.PV

/-!
### Eventual saturation

Call `f` in degree `d` a candidate if it becomes a form after multiplying
by *any* form of positive degree. Multiplying by the coordinates realizes
candidates inside tuples of forms of degree `d + 1`. Noetherianity forces
bounded generating degrees, so at high degree every candidate already is
a form.
-/

namespace SAV.PV

variable (X : PV)

private def Candidate (d : ℕ) (f : X → ℂ) : Prop :=
  ∀ m : ℕ, 0 < m → ∀ g ∈ X.forms m, f * g ∈ X.forms (d + m)

/-- Recover a candidate from a tuple of its coordinate multiples. -/
private noncomputable def readCoeff (d : ℕ) :
    (X.ι → MvPolynomial X.ι ℂ) →+ (X → ℂ) where
  toFun A x := X.ev (homogeneousComponent (d + 1) (A (X.lead x))) x
  map_zero' := by ext; simp
  map_add' := by intros; ext; simp

/-- Growing submodules generated by polynomial tables for candidates. -/
private noncomputable def candidateSpan (D : ℕ) :
    Submodule (MvPolynomial X.ι ℂ) (X.ι → MvPolynomial X.ι ℂ) :=
  Submodule.span _ {A | ∃ d ≤ D, ∃ f, Candidate X d f ∧
    ∀ i, IsHomogeneous (A i) (d + 1) ∧ X.ev (A i) = f * X.var i}

private theorem readCoeff_smul (n : ℕ) {d : ℕ} {A : X.ι → MvPolynomial X.ι ℂ}
    {f : X → ℂ}
    (hA : ∀ i, IsHomogeneous (A i) (d + 1) ∧ X.ev (A i) = f * X.var i)
    {m : ℕ} {B : MvPolynomial X.ι ℂ} (hB : IsHomogeneous B m) :
    readCoeff X n (B • A) = if n = d + m then f * X.ev B else 0 := by
  funext x
  have hx : X.var (X.lead x) x = 1 := X.coord_lead x
  change X.ev (homogeneousComponent (n + 1) (B * A (X.lead x))) x = _
  rw [homogeneousComponent_of_mem (hB.mul (hA _).1),
      show m + (d + 1) = d + m + 1 by omega]
  simp only [add_left_inj]
  split
  · rw [map_mul, (hA _).2, Pi.mul_apply, Pi.mul_apply, Pi.mul_apply, hx, mul_one, mul_comm]
  · rw [map_zero]

private theorem readCoeff_mem {D n : ℕ} (hn : D < n)
    {A : X.ι → MvPolynomial X.ι ℂ} (h : A ∈ candidateSpan X D) :
    readCoeff X n A ∈ X.forms n := by
  unfold candidateSpan at h
  induction h using Submodule.closure_induction with
  | zero => simp
  | add _ _ _ _ h k =>
      rw [map_add]
      exact Submodule.add_mem _ h k
  | smul_mem B A h =>
      obtain ⟨d, hd, f, hf, hA⟩ := h
      rw [← sum_homogeneousComponent B, Finset.sum_smul, map_sum]
      apply Submodule.sum_mem
      intro m _
      have hB := homogeneousComponent_isHomogeneous m B
      rw [readCoeff_smul X n hA hB]
      split
      · subst n
        exact hf m (by omega) _ ⟨_, hB, rfl⟩
      · exact Submodule.zero_mem _

private theorem eventually_candidate :
    ∀ᶠ n in atTop, ∀ f, Candidate X n f → f ∈ X.forms n := by
  have hm : Monotone (candidateSpan X) := by
    intro d e h
    apply Submodule.span_mono
    rintro A ⟨n, hn, hA⟩
    exact ⟨n, hn.trans h, hA⟩
  obtain ⟨D, hD⟩ : ∃ D, ∀ n, D ≤ n → candidateSpan X D = candidateSpan X n :=
    monotone_stabilizes_iff_noetherian.mpr inferInstance ⟨_, hm⟩
  refine (eventually_gt_atTop D).mono fun n hn f hf ↦ ?_
  have hmultiples (i : X.ι) : ∃ P, IsHomogeneous P (n + 1) ∧ X.ev P = f * X.var i :=
    hf 1 Nat.one_pos _ (X.var_mem i)
  choose A hA using hmultiples
  have hr : readCoeff X n A = f := by
    simpa using readCoeff_smul X n hA (isHomogeneous_one _ _)
  rw [← hr]
  apply readCoeff_mem X hn
  rw [hD n hn.le]
  exact Submodule.subset_span ⟨n, le_rfl, f, hf, hA⟩

private theorem downward {p : ℕ → Prop}
    (he : ∀ᶠ k in atTop, p k)
    (step : ∀ k, (∀ l > k, p l) → p k) : p 0 := by
  obtain ⟨K, h⟩ := eventually_atTop.mp he
  induction K with
  | zero => exact h 0 le_rfl
  | succ K ih => exact ih fun k hk ↦ step k fun l hl ↦ h l (by omega)

/-- A scalar function that locally looks like a form of degree `d`
(with denominators cleared) is indeed a form. -/
@[expose] def Saturated (d : ℕ) : Prop :=
  ∀ f : X → ℂ,
    (∀ x, ∃ n, ∃ g ∈ X.forms n, g x ≠ 0 ∧ f * g ∈ X.forms (d + n)) →
    f ∈ X.forms d

/-- Sections of sufficiently high degree are forms. Only the local
representation as a ratio of forms is needed. -/
theorem eventually_saturated : ∀ᶠ d in atTop, X.Saturated d := by
  obtain ⟨D, hD⟩ := eventually_atTop.mp (eventually_candidate X)
  refine (eventually_ge_atTop D).mono fun d hd f hf ↦ ?_
  let R (n) := (X.forms (d + n)).comap (LinearMap.mulLeft ℂ f)
  have he : ∀ᶠ n in atTop, X.forms n ≤ R n := by
    apply X.eventually_forms_le R
    · intro m n
      apply Submodule.mul_le.mpr
      intro g hg h hh
      change f * g ∈ X.forms (d + m) at hg
      change f * (g * h) ∈ X.forms (d + (m + n))
      rw [← mul_assoc, ← add_assoc, ← forms_mul]
      exact Submodule.mul_mem_mul hg hh
    · intro x
      obtain ⟨n, g, hg, hx, hfg⟩ := hf x
      exact ⟨n, g, hfg, hg, hx⟩
  have h0 : X.forms 0 ≤ R 0 := by
    apply downward he
    intro n ih g hg
    change f * g ∈ X.forms (d + n)
    apply hD _ (by omega)
    intro m hm h hh
    rw [mul_assoc, add_assoc]
    apply ih (n + m) (by omega)
    rw [← forms_mul]
    exact Submodule.mul_mem_mul hg hh
  simpa using (show f * 1 ∈ X.forms (d + 0) from h0 X.one_mem)

end SAV.PV
