module

public import OAI.NumberTheory.Transcendence.MumfordTate.A.PI
public import OAI.NumberTheory.Transcendence.Eff.MvPolynomial

/-!
# PI oracle after adjoining a root

Given the PI oracle for x, append a root z of a monic polynomial
with coefficients polynomial in x; provided the degree of z is
the full degree over an ambient field K containing x, the new
relation ideal is obtained by just adding the root equation.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Effective.PIAdjoin

open Set Filter Topology


open MvPolynomial Polynomial

variable {ι : Type} {K : IntermediateField qbar ℂ}

abbrev Poly (ι : Type) := MvPolynomial ι qbar

def ext (x : ι → ℂ) (z : ℂ) (i : Option ι) := i.elim z x

def join : Polynomial (Poly ι) →+* Poly (Option ι) :=
  Polynomial.eval₂RingHom (rename some).toRingHom (MvPolynomial.X none)

@[simp] lemma join_C (p : Poly ι) : join (Polynomial.C p) = rename some p := by
  simp [join]

@[simp] lemma join_X : join Polynomial.X = (MvPolynomial.X none : Poly (Option ι)) := by
  simp [join]

lemma surj_join : Function.Surjective (join (ι := ι)) := by
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => exact ⟨Polynomial.C (MvPolynomial.C a), by simp⟩
  | add p q ih jj =>
    obtain ⟨p, rfl⟩ := ih
    obtain ⟨q, rfl⟩ := jj
    exact ⟨_, map_add ..⟩
  | mul_X p i ih =>
    obtain ⟨p, rfl⟩ := ih
    cases i with
    | none => exact ⟨p * Polynomial.X, by simp⟩
    | some i => exact ⟨p * Polynomial.C (MvPolynomial.X i), by simp⟩

def coeTuple (x : ι → K) : ι → ℂ := fun i => x i

lemma eval_join (x : ι → K) (z : ℂ) (p : Polynomial (Poly ι)) :
    MvPolynomial.aeval (ext (coeTuple x) z) (join p) =
      Polynomial.aeval z (p.map (MvPolynomial.aeval x).toRingHom) := by
  induction p using Polynomial.induction_on' with
  | add p q ih jj => simp [ih, jj]
  | monomial n a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial]
    simp only [_root_.map_mul, join_C, aeval_rename, _root_.map_pow, join_X,
      MvPolynomial.aeval_X, Polynomial.map_mul, Polynomial.map_C, Polynomial.aeval_C,
      Polynomial.map_pow, Polynomial.map_X, Polynomial.aeval_X]
    exact congrArg (· * z ^ n) (aeval_algebraMap_apply ℂ x a)

variable (x : ι → K) (z : ℂ)

lemma mem_of_small (I : Ideal (Poly (Option ι)))
    (hI : periodIdeal qbar (coeTuple x) ≤ I.comap (rename some))
    (p : Polynomial (Poly ι)) (h : join p ∈ periodIdeal qbar (ext (coeTuple x) z))
    (hd : p.degree < (minpoly K z).degree) : join p ∈ I := by
  have he : MvPolynomial.aeval (ext (coeTuple x) z) (join p) = 0 := h
  rw [eval_join] at he
  have hp : p.map (MvPolynomial.aeval x).toRingHom = 0 := by
    by_contra hn
    exact hd.not_ge ((minpoly.degree_le_of_ne_zero K z hn he).trans degree_map_le)
  rw [p.as_sum_support_C_mul_X_pow, map_sum]
  apply sum_mem
  intro i _
  rw [_root_.map_mul, join_C]
  apply I.mul_mem_right
  apply hI
  change MvPolynomial.aeval (coeTuple x) (p.coeff i) = 0
  rw [show coeTuple x = algebraMap K ℂ ∘ x from rfl, MvPolynomial.aeval_algebraMap_apply]
  have hi : MvPolynomial.aeval x (p.coeff i) = 0 := by
    simpa using congrArg (fun p => p.coeff i) hp
  rw [hi, map_zero]

structure Root (p : Polynomial (Poly ι)) : Prop where
  monic : p.Monic
  vanish : join p ∈ periodIdeal qbar (ext (coeTuple x) z)
  degree : p.degree ≤ (minpoly K z).degree

lemma ideal (ps : List (Poly ι)) (hps : Ideal.span {p | p ∈ ps} = periodIdeal qbar (coeTuple x))
    (p : Polynomial (Poly ι)) (h : Root x z p) :
    Ideal.span {q | q ∈ join p :: ps.map (rename some)} =
      periodIdeal qbar (ext (coeTuple x) z) := by
  apply le_antisymm
  · apply Ideal.span_le.mpr
    intro q hq
    rcases List.mem_cons.mp hq with rfl|hq
    · exact h.vanish
    obtain ⟨q, hq', rfl⟩ := List.mem_map.mp hq
    change MvPolynomial.aeval _ _ = 0
    rw [aeval_rename]
    change q ∈ periodIdeal qbar (coeTuple x)
    rw [← hps]
    exact Ideal.subset_span hq'
  · intro q hq
    obtain ⟨q, rfl⟩ := surj_join q
    rw [← modByMonic_add_div q p, map_add, _root_.map_mul] at hq ⊢
    apply add_mem
    · apply mem_of_small x z
      · rw [← hps]
        apply Ideal.span_le.mpr
        intro q hq
        exact Ideal.subset_span (List.mem_cons_of_mem _ (List.mem_map_of_mem hq))
      · simpa using sub_mem hq (Ideal.mul_mem_right (join (q /ₘ p)) _ h.vanish)
      · exact (degree_modByMonic_lt q h.monic).trans_le h.degree
    · exact Ideal.mul_mem_right _ _ (Ideal.subset_span (List.mem_cons_self ..))

theorem oracle : Can (ALL (ι : Type) [ERep ι]
    (K : IntermediateField qbar ℂ) (x : ι → K) (z : ℂ),
    ringOps qbar ⟶ₑ PIOracle (coeTuple x) ⟶ₑ
    INPUT p, ALL _ : Root x z p, PIOracle (ext (coeTuple x) z)) := by
  eff_intro ι _ K x z _ o p h
  eff_obtain ps hp := o
  eff_use join p :: ps.map (rename some)
  · unfold join
    eff
  · exact ideal x z ps hp p h

open IntermediateField

lemma binomial (i : ι) (n : ℕ) (hn : 0 < n)
    (h : z^n = x i) (hd : Module.finrank K K⟮z⟯ = n) :
    Root x z (Polynomial.X^n - Polynomial.C (MvPolynomial.X i)) where
  monic := monic_X_pow_sub_C _ hn.ne'
  vanish := by
    change MvPolynomial.aeval _ _ = 0
    rw [eval_join]
    simp [h]
  degree := by
    have hi : IsIntegral K z := by
      refine ⟨_, monic_X_pow_sub_C (x i) hn.ne', ?_⟩
      simpa [sub_eq_zero]
    rw [degree_X_pow_sub_C hn, degree_eq_natDegree (minpoly.ne_zero hi),
      ← adjoin.finrank hi, hd]

end OAI.NumberTheory.Transcendence.Effective.PIAdjoin
