module

public import OAI.RingTheory.Frobenius.PBasis
public import Mathlib.Basic.Finite.Sum
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Logic.Equiv.Fin.Basic
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Reindexing and iterating p-expansions

Splitting the indexing family into two parts factors each monomial and writes the
expansion as an iterated sum. Reindexing by a bijection also transports the
Cartier coefficients. Decomposing the exponents into digits combines a p-expansion
with a q-expansion and gives a basis for all iterates of Frobenius.
-/

@[expose] public section

namespace OAI.RingTheory.Frobenius

open Function

variable {ι κ M R : Type*} [Finite ι] [Finite κ] [CommMonoid M] [CommRing R] {p : ℕ}

/-! ## Index sum and option -/

lemma pMonomial_sum (x : ι ⊕ κ → M) (e : ι ⊕ κ → Fin p) :
    pMonomial x e =
      pMonomial (x ∘ Sum.inl) (e ∘ Sum.inl) * pMonomial (x ∘ Sum.inr) (e ∘ Sum.inr) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq, Fintype.prod_sum_type]
  rfl

lemma pMonomial_sum_elim (x : ι → M) (y : κ → M) (e : ι → Fin p) (f : κ → Fin p) :
    pMonomial (Sum.elim x y) (Sum.elim e f) = pMonomial x e * pMonomial y f :=
  pMonomial_sum _ _

lemma pMonomial_option (x : Option ι → M) (e : Option ι → Fin p) :
    pMonomial x e = pMonomial (x ∘ some) (e ∘ some) * x none ^ (e none).val := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, Fintype.prod_option, mul_comm]
  rfl

lemma pMonomial_option_elim' (y : M) (x : ι → M) (f : Fin p) (e : ι → Fin p) :
    pMonomial (Option.elim' y x) (Option.elim' f e) = pMonomial x e * y ^ f.val :=
  pMonomial_option _ _

lemma pSum_sum_type [Fintype (κ → Fin p)] (x : ι ⊕ κ → R)
    (c : (ι ⊕ κ → Fin p) → R) :
    pSum p x c = ∑ f, pSum p (x ∘ Sum.inl) (fun e ↦ c (Sum.elim e f)) *
      pMonomial (x ∘ Sum.inr) f := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (ι ⊕ κ → Fin p)
  rw [pSum_eq, ← (Equiv.sumArrowEquivProdArrow ι κ (Fin p)).symm.sum_comp,
    Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pSum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pMonomial_sum, ← mul_assoc]
  rfl

lemma pSum_sum_elim [Fintype (κ → Fin p)] (x : ι → R) (y : κ → R)
    (c : (ι ⊕ κ → Fin p) → R) :
    pSum p (Sum.elim x y) c = ∑ f, pSum p x (fun e ↦ c (Sum.elim e f)) * pMonomial y f :=
  pSum_sum_type _ _

lemma pSum_option (x : Option ι → R) (c : (Option ι → Fin p) → R) :
    pSum p x c = ∑ f, pSum p (x ∘ some) (fun e ↦ c (Option.elim' f e)) *
      x none ^ f.val := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (Option ι → Fin p)
  let ϕ := Equiv.piOptionEquivProd (β := fun _ : Option ι ↦ Fin p)
  rw [pSum_eq, ← ϕ.symm.sum_comp, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pSum_eq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  have : ϕ.symm (f, e) = Option.elim' f e := by funext i; cases i <;> rfl
  rw [this, pMonomial_option, ← mul_assoc]
  rfl

lemma pSum_option_elim' (y : R) (x : ι → R) (c : (Option ι → Fin p) → R) :
    pSum p (Option.elim' y x) c =
      ∑ f, pSum p x (fun e ↦ c (Option.elim' f e)) * y ^ f.val :=
  pSum_option _ _

/-! ## Empty and singleton index -/

lemma pMonomial_of_isEmpty [IsEmpty ι] (x : ι → M) (e : ι → Fin p) : pMonomial x e = 1 := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, Fintype.prod_empty]

lemma pSum_of_isEmpty [IsEmpty ι] (x : ι → R) (c : (ι → Fin p) → R) (e : ι → Fin p) :
    pSum p x c = c e ^ p := by
  classical
  rw [pSum_eq, Fintype.sum_unique, pMonomial_of_isEmpty, mul_one,
    Subsingleton.elim (default : ι → Fin p) e]

lemma pMonomial_of_unique [Unique ι] (x : ι → M) (e : ι → Fin p) :
    pMonomial x e = x default ^ (e default).val := by rw [pMonomial_eq, Fintype.prod_unique]

lemma pSum_of_unique [Unique ι] (x : ι → R) (c : (ι → Fin p) → R) :
    pSum p x c = ∑ j : Fin p, c (fun _ ↦ j) ^ p * x default ^ j.val := by
  classical
  rw [pSum_eq, ← (Equiv.funUnique ι (Fin p)).symm.sum_comp]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [pMonomial_of_unique]
  rfl

/-! ## Injective reindexing -/

section
variable [NeZero p]

lemma pMonomial_extend (x : κ → M) (e : ι → Fin p) {f : ι → κ} (hf : Injective f) :
    pMonomial x (extend f e 0) = pMonomial (x ∘ f) e := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq]
  symm
  refine Fintype.prod_of_injective f hf _ _ ?_ ?_
  · intro i hi
    rw [extend_apply' _ _ _ hi]
    simp
  · intro i
    rw [hf.extend_apply]
    rfl

omit [Finite ι] [Finite κ] in
private lemma exp_extend_injective {f : ι → κ} (hf : Injective f) :
    Injective (fun e : ι → Fin p ↦ extend f e 0) := by
  intro e d he
  funext i
  simpa only [hf.extend_apply] using congrFun he (f i)

lemma pSum_extend (x : κ → R) (c : (ι → Fin p) → R) {f : ι → κ} (hf : Injective f) :
    pSum p x (extend (fun e ↦ extend f e 0) c 0) = pSum p (x ∘ f) c := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  rw [pSum_eq, pSum_eq]
  symm
  refine Fintype.sum_of_injective _ (exp_extend_injective hf) _ _ ?_ ?_
  · intro e he
    rw [extend_apply' _ _ _ he, Pi.zero_apply, zero_pow (NeZero.ne p), zero_mul]
  · intro e
    rw [(exp_extend_injective hf).extend_apply, pMonomial_extend _ _ hf]

variable {x : κ → R}

/-- A subfamily of a p-independent family is p-independent. -/
lemma IsPIndependent.subfamily (hx : IsPIndependent p x) (f : ι → κ) (hf : Injective f) :
    IsPIndependent p (x ∘ f) := by
  intro c d he
  rw [← pSum_extend _ _ hf, ← pSum_extend _ _ hf] at he
  funext e
  simpa only [(exp_extend_injective hf).extend_apply] using
    congrFun (hx he) (extend f e 0)

lemma IsPSpanning.of_subfamily (f : ι → κ) (hf : Injective f)
    (h : IsPSpanning p (x ∘ f)) :
    IsPSpanning p x := by
  intro r
  obtain ⟨c, rfl⟩ := h r
  exact ⟨_, pSum_extend _ _ hf⟩

lemma IsPIndependent.reindex (hx : IsPIndependent p x) (f : ι ≃ κ) :
    IsPIndependent p (x ∘ f) :=
  hx.subfamily f f.injective

lemma IsPSpanning.reindex (hx : IsPSpanning p x) (f : ι ≃ κ) :
    IsPSpanning p (x ∘ f) := by
  refine IsPSpanning.of_subfamily f.symm f.symm.injective ?_
  simpa [Function.comp_assoc] using hx

lemma IsPBasis.reindex (hx : IsPBasis p x) (f : ι ≃ κ) :
    IsPBasis p (x ∘ f) :=
  ⟨hx.independent.reindex f, hx.spanning.reindex f⟩

end

lemma pMonomial_reindex (x : κ → M) (f : ι ≃ κ) (e : ι → Fin p) :
    pMonomial (x ∘ f) e = pMonomial x (e ∘ f.symm) := by
  let := Fintype.ofFinite ι
  let := Fintype.ofFinite κ
  rw [pMonomial_eq, pMonomial_eq]
  exact Fintype.prod_equiv f _ _ (by simp)

lemma pSum_reindex (x : κ → R) (f : ι ≃ κ) (c : (ι → Fin p) → R) :
    pSum p (x ∘ f) c = pSum p x (fun e ↦ c (e ∘ f)) := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (κ → Fin p)
  rw [pSum_eq, pSum_eq]
  refine Fintype.sum_equiv (f.arrowCongr (Equiv.refl _)) _ _ fun e ↦ ?_
  rw [pMonomial_reindex]
  change _ = c ((e ∘ f.symm) ∘ f) ^ _ * pMonomial x (e ∘ f.symm)
  simp [Function.comp_assoc]

lemma IsPBasis.coeff_reindex [NeZero p] {x : κ → R} (hx : IsPBasis p x)
    (f : ι ≃ κ) (r : R) (e : ι → Fin p) :
    (hx.reindex f).coeff r e = hx.coeff r (e ∘ f.symm) := by
  have := ((hx.reindex f).pSum_coeff r).trans (hx.pSum_coeff r).symm
  rw [pSum_reindex] at this
  simpa [Function.comp_assoc] using congrFun (hx.1 this) (e ∘ f.symm)

/-! ## Iterating a p-expansion -/

variable {q : ℕ}

/-- Exponents for iterated Frobenius: pair low digits in `[0,p)` with high digits
in `[0,q)`, giving exponents in `[0,q*p)`. -/
def pDigitEquiv :
    ((ι → Fin p) × (ι → Fin q)) ≃ (ι → Fin (q * p)) :=
  (Equiv.prodComm _ _).trans ((Equiv.arrowProdEquivProdArrow ι (fun _ ↦ Fin q)
    (fun _ ↦ Fin p)).symm.trans ((Equiv.refl _).arrowCongr finProdFinEquiv))

omit [Finite ι] in
lemma pDigitEquiv_val (e : ι → Fin p) (f : ι → Fin q) (i : ι) :
    (pDigitEquiv (e, f) i).val = (e i).val + p * (f i).val := rfl

lemma pMonomial_pDigitEquiv (x : ι → M) (e : ι → Fin p) (f : ι → Fin q) :
    pMonomial x (pDigitEquiv (e, f)) = pMonomial x f ^ p * pMonomial x e := by
  let := Fintype.ofFinite ι
  rw [pMonomial_eq, pMonomial_eq, pMonomial_eq, ← Finset.prod_pow, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [pDigitEquiv_val, pow_add, pow_mul', mul_comm]

variable [NeZero p] [IsFrobeniusExponent R p]

lemma pSum_mul_index (x : ι → R) (c : (ι → Fin (q * p)) → R) :
    pSum (q * p) x c = pSum p x (fun e ↦ pSum q x (fun f ↦ c (pDigitEquiv (e, f)))) := by
  let := Fintype.ofFinite (ι → Fin p)
  let := Fintype.ofFinite (ι → Fin q)
  let := Fintype.ofFinite (ι → Fin (q * p))
  rw [pSum_eq, ← pDigitEquiv.sum_comp, Fintype.sum_prod_type]
  rw [pSum_eq (p := p)]
  refine Finset.sum_congr rfl fun e _ ↦ ?_
  rw [pSum_eq, ← frobeniusPower_apply (p := p), map_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [pMonomial_pDigitEquiv, pow_mul, frobeniusPower_apply, mul_pow, mul_assoc]

lemma IsPIndependent.mul_index {x : ι → R} (hq : IsPIndependent q x)
    (hp : IsPIndependent p x) : IsPIndependent (q * p) x := by
  intro c d he
  rw [pSum_mul_index, pSum_mul_index] at he
  funext e
  obtain ⟨⟨e, f⟩, rfl⟩ := pDigitEquiv.surjective e
  exact congrFun (hq (congrFun (hp he) e)) f

lemma IsPSpanning.mul_index {x : ι → R} (hq : IsPSpanning q x)
    (hp : IsPSpanning p x) : IsPSpanning (q * p) x := by
  intro r
  obtain ⟨c, rfl⟩ := hp r
  choose d hd using (fun e ↦ hq (c e))
  refine ⟨fun g ↦ uncurry d (pDigitEquiv.symm g), ?_⟩
  rw [pSum_mul_index]
  simp only [Equiv.symm_apply_apply, uncurry_apply_pair, hd]

lemma IsPBasis.mul_index {x : ι → R} (hq : IsPBasis q x)
    (hp : IsPBasis p x) : IsPBasis (q * p) x :=
  ⟨hq.independent.mul_index hp.independent, hq.spanning.mul_index hp.spanning⟩

lemma IsPBasis.coeff_mul_index {x : ι → R} (hq : IsPBasis q x) (hp : IsPBasis p x)
    (r : R) (e : ι → Fin p) (f : ι → Fin q) :
    (hq.mul_index hp).coeff r (pDigitEquiv (e, f)) = hq.coeff (hp.coeff r e) f := by
  have h := ((hq.mul_index hp).pSum_coeff r).trans (hp.pSum_coeff r).symm
  rw [pSum_mul_index] at h
  exact congrFun (hq.1 ((congrFun (hp.1 h) e).trans (hq.pSum_coeff _).symm)) f

lemma pSum_one_index (x : ι → R) (c : (ι → Fin 1) → R) :
    pSum 1 x c = c 0 := by
  classical
  let := Fintype.ofFinite ι
  rw [pSum_eq, Fintype.sum_unique, Subsingleton.elim (default : ι → Fin 1) 0, pMonomial_eq]
  simp

lemma isPBasis_one_index (x : ι → R) : IsPBasis 1 x := by
  constructor
  · intro c d h
    funext e
    rw [pSum_one_index, pSum_one_index] at h
    rw [Subsingleton.elim e 0, h]
  · intro r
    exact ⟨fun _ ↦ r, pSum_one_index _ _⟩

lemma IsPIndependent.pow {x : ι → R} (hx : IsPIndependent p x) (n : ℕ) :
    IsPIndependent (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (isPBasis_one_index x).independent
  | succ n ih => rw [pow_succ]; exact ih.mul_index hx

lemma IsPSpanning.pow {x : ι → R} (hx : IsPSpanning p x) (n : ℕ) :
    IsPSpanning (p ^ n) x := by
  induction n with
  | zero => rw [pow_zero]; exact (isPBasis_one_index x).spanning
  | succ n ih => rw [pow_succ]; exact ih.mul_index hx

lemma IsPBasis.pow {x : ι → R} (hx : IsPBasis p x) (n : ℕ) :
    IsPBasis (p ^ n) x :=
  ⟨hx.independent.pow n, hx.spanning.pow n⟩

end OAI.RingTheory.Frobenius
