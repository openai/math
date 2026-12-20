module
public import OAI.NumberTheory.ShaAV.MX.RI.Short
public import OAI.NumberTheory.ShaAV.Taylor.Index
public import OAI.NumberTheory.ShaAV.Taylor.Core

/-!
# Series represented by words with short coefficients

We use words zero-based and truncate jets inclusively, as in `SAV.Taylor`.
Products of represented series admit a cost estimate with **no**
combinatorial loss: coefficients are indexed by words, so in the
product (concatenation) there is no summation for each coefficient.
-/

@[expose] public section
noncomputable section

namespace SAV.MX.RI

open MvPowerSeries

variable {ι σ τ : Type} [Fintype ι]

/-- Data for arithmetic combinations of coordinate series. -/
structure Alphabet (ι σ : Type) where
  K : OAI.NumberTheory.ShaFiniteness.Amb
  S : Set Nat.Primes
  y : ι → MvPowerSeries σ ℂ

namespace Alphabet

/-- Series represented by words of length `n` at cost `c`. -/
def Spells (A : Alphabet ι σ) (n : ℕ) (c : ℝ) (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ q : (Fin n → ι) → ℂ,
    (∀ W, Short A.K A.S c (q W)) ∧ f = ∑ W, q W • ∏ i, A.y (W i)

/-- Representation through weight `m`. -/
def Jet (A : Alphabet ι σ) (n : ℕ) (c : ℝ) (w : σ → ℕ) (m : ℕ)
    (f : MvPowerSeries σ ℂ) : Prop :=
  ∃ g, A.Spells n c g ∧ Taylor.cut w m g = Taylor.cut w m f

variable {A : Alphabet ι σ} {n r : ℕ} {c c' : ℝ} {f g : MvPowerSeries σ ℂ} {x : ℂ}

namespace Spells

lemma mono (h : A.Spells n c f) (hc : c ≤ c') : A.Spells n c' f := by
  obtain ⟨q,hq,rfl⟩ := h
  exact ⟨q, fun W ↦ (hq W).mono hc, rfl⟩

lemma jet (h : A.Spells n c f) (w : σ → ℕ) (m : ℕ) : A.Jet n c w m f :=
  ⟨f,h,rfl⟩

lemma sub (hf : A.Spells n c f) (hg : A.Spells n c g) : A.Spells n (c + 1) (f - g) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  exact ⟨fun W ↦ p W - q W, fun W ↦ (hp W).sub (hq W),
    by rw [← Finset.sum_sub_distrib]; simp only [sub_smul]⟩

lemma smul (hf : A.Spells n c f) (hx : Short A.K A.S c' x) :
    A.Spells n (c' + c) (x • f) := by
  obtain ⟨p,hp,rfl⟩ := hf
  exact ⟨fun W ↦ x * p W, fun W ↦ hx.mul (hp W),
    by simp only [Finset.smul_sum, mul_smul]⟩

lemma sum [Fintype τ] {f : τ → MvPowerSeries σ ℂ} (d : τ → ℝ)
    (hc : ∑ i, Real.exp (d i) ≤ Real.exp c)
    (hf : ∀ i, A.Spells n (d i) (f i)) :
    A.Spells n c (∑ i, f i) := by
  choose p hp h using hf
  refine ⟨fun W ↦ ∑ i, p i W, fun W ↦ Short.sum' d hc (fun i _ ↦ hp i W), ?_⟩
  simp_rw [h, Finset.sum_smul]
  exact Finset.sum_comm

lemma zero : A.Spells n c 0 :=
  ⟨fun _ ↦ 0, fun _ ↦ Short.zero, by simp⟩

lemma one : A.Spells 0 0 1 :=
  ⟨fun _ ↦ 1, fun _ ↦ Short.one, by simp⟩

lemma linear {b : ι → ℂ} (hb : ∀ i, Short A.K A.S c (b i)) :
    A.Spells 1 c (∑ i, C (b i) * A.y i) := by
  refine ⟨fun W ↦ b (W 0), fun W ↦ hb (W 0), ?_⟩
  rw [← (Equiv.funUnique (Fin 1) ι).sum_comp]
  apply Finset.sum_congr rfl
  intro W _
  rw [Fin.prod_univ_one, Algebra.smul_def]
  rfl

lemma mul (hf : A.Spells n c f) (hg : A.Spells r c' g) :
    A.Spells (n+r) (c+c') (f*g) := by
  obtain ⟨p,hp,rfl⟩ := hf
  obtain ⟨q,hq,rfl⟩ := hg
  let e := Fin.appendEquiv (α := ι) n r
  refine ⟨fun W ↦ p (e.symm W).1 * q (e.symm W).2, fun W ↦ (hp _).mul (hq _), ?_⟩
  rw [← e.sum_comp, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [e.symm_apply_apply, Finset.mul_sum, smul_mul_smul_comm]
  refine Finset.sum_congr rfl fun P _ ↦ Finset.sum_congr rfl fun Q _ ↦ ?_
  rw [Fin.prod_univ_add]
  simp [e, Fin.appendEquiv]

lemma pow (hf : A.Spells 1 c f) (n : ℕ) : A.Spells n (c*n) (f^n) := by
  induction n with
  | zero => simpa using one
  | succ n ih => rw [pow_succ, Nat.cast_succ, mul_add, mul_one]; exact ih.mul hf

end Spells

variable {w : σ → ℕ} {m : ℕ}

namespace Jet

lemma mono (h : A.Jet n c w m f) (hc : c ≤ c') : A.Jet n c' w m f := by
  obtain ⟨_,hf,he⟩ := h
  exact ⟨_,hf.mono hc,he⟩

lemma congr (h : A.Jet n c w m f) (he : Taylor.cut w m f = Taylor.cut w m g) :
    A.Jet n c w m g := by
  obtain ⟨_,hf,h⟩ := h
  exact ⟨_,hf,h.trans he⟩

lemma zero : A.Jet n c w m 0 := Spells.zero.jet w m

lemma sub (hf : A.Jet n c w m f) (hg : A.Jet n c w m g) :
    A.Jet n (c + 1) w m (f - g) := by
  obtain ⟨_,hf,hf'⟩ := hf
  obtain ⟨_,hg,hg'⟩ := hg
  exact ⟨_,hf.sub hg, by rw [map_sub, map_sub, hf', hg']⟩

lemma smul (hf : A.Jet n c w m f) (hx : Short A.K A.S c' x) :
    A.Jet n (c' + c) w m (x • f) := by
  obtain ⟨_,hf,hf'⟩ := hf
  exact ⟨_,hf.smul hx, by rw [map_smul, map_smul, hf']⟩

lemma sum [Fintype τ] {f : τ → MvPowerSeries σ ℂ} (d : τ → ℝ)
    (hc : ∑ i, Real.exp (d i) ≤ Real.exp c)
    (hf : ∀ i, A.Jet n (d i) w m (f i)) :
    A.Jet n c w m (∑ i, f i) := by
  choose _ hf he using hf
  exact ⟨_,Spells.sum d hc hf, by simp only [map_sum, he]⟩

lemma mul {k : ℕ} (hf : A.Jet n c w m f) (hg : A.Spells r c' g)
    (hz : ∀ d, Finsupp.weight w d < k → coeff d g = 0) :
    A.Jet (n+r) (c+c') w (m+k) (f*g) := by
  classical
  obtain ⟨f',hf,h⟩ := hf
  rw [Taylor.cut_eq_cut_iff] at h
  refine ⟨_,hf.mul hg, ?_⟩
  rw [Taylor.cut_eq_cut_iff]
  intro d hd
  rw [coeff_mul, coeff_mul]
  apply Finset.sum_congr rfl
  rintro ⟨a,b⟩ hab
  have hab' : a + b = d := Finset.mem_antidiagonal.mp hab
  rw [← hab', map_add] at hd
  by_cases hb : b.weight w < k
  · simp [hz b hb]
  · simp [h a (by omega)]

end Jet

/-- Coefficient bound on words. Includes a cardinality charge
so that the constant `C` works directly for combinations. -/
structure Growth (A : Alphabet ι σ) (C : ℝ) : Prop where
  nonneg : 0 ≤ C
  words : ∀ (n : ℕ) (W : Fin n → ι) (d : σ →₀ ℕ),
    Short A.K A.S (C * (n + d.degree) - Fintype.card ι * (n : ℝ)) (coeff d (∏ i, A.y (W i)))

/-- Monomials available as words at unit rate. -/
structure Basis (A : Alphabet ι σ) (C : ℝ) : Prop extends A.Growth C where
  one : A.Spells 1 C 1
  vars : ∀ i, A.Spells 1 C (X i)

variable {C : ℝ}

lemma card_words (ι : Type) [Fintype ι] (n : ℕ) :
    (Fintype.card (Fin n → ι) : ℝ) ≤ Real.exp (Fintype.card ι * (n : ℝ)) := by
  rw [Fintype.card_fun, Fintype.card_fin, Nat.cast_pow, mul_comm, Real.exp_nat_mul]
  gcongr
  linarith [Real.add_one_le_exp (Fintype.card ι)]

lemma Growth.coeff (h : A.Growth C) (hf : A.Spells n c f) (d : σ →₀ ℕ) :
    Short A.K A.S (c + C * (n + d.degree)) (coeff d f) := by
  obtain ⟨q,hq,rfl⟩ := hf
  simp only [map_sum, map_smul, smul_eq_mul]
  exact (Short.sum_univ (card_words ι n)
    (fun W ↦ (hq W).mul (h.words n W d))).mono (by linarith)

private lemma monomialAux (h : A.Basis C) (d : σ →₀ ℕ) :
    A.Spells d.degree (C * d.degree) (monomial d 1) := by
  induction d using Finsupp.induction_linear with
  | zero => simpa using Spells.one
  | add d e hd he =>
    simpa [monomial_mul_monomial, mul_add] using hd.mul he
  | single i n =>
    simpa [X_pow_eq] using (h.vars i).pow n

lemma Basis.monomial (h : A.Basis C) {d : σ →₀ ℕ} (hn : d.degree ≤ n) :
    A.Spells n (C * n) (monomial d 1) := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le hn
  simpa [mul_add] using (monomialAux h d).mul (h.one.pow k)

section

variable {K : OAI.NumberTheory.ShaFiniteness.Amb}

def enlarge (A : Alphabet ι σ) (K : OAI.NumberTheory.ShaFiniteness.Amb) := { A with K }

lemma Jet.enlarge (h : A.Jet n c w m f) (hK : A.K ≤ K) :
    (A.enlarge K).Jet n c w m f := by
  obtain ⟨g,⟨q,hq,rfl⟩,hg⟩ := h
  exact ⟨_,⟨q,fun W ↦ (hq W).scale hK (Set.Subset.refl _),rfl⟩,hg⟩

lemma Growth.enlarge (h : A.Growth C) (hK : A.K ≤ K) : (A.enlarge K).Growth C :=
  ⟨h.nonneg,fun n W d ↦ (h.words n W d).scale hK (Set.Subset.refl _)⟩

end

end Alphabet

end SAV.MX.RI
