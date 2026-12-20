module

public import OAI.RingTheory.LogValuation.Refinement
public import OAI.RingTheory.LogValuation.OrthogonalPMonomials
import OAI.RingTheory.Frobenius.Reindex

/-!
# Orthogonality of a lifted p-basis

Let `t` realize a basis of the value group of `m`. Let `X` be unit lifts of a
p-basis `x` in the residue field. Divide a p-expansion in `(t, X)` by a dominant
term of the form `d^p t^a`. Comparing exponents modulo `p` shows that only terms
with toric exponents `a` survive reduction. Their sum is a p-expansion in `x`.

Consequently `(t, X)` is orthogonal for `m`. Orthogonality of `x` for a residue
valuation also gives orthogonality for the corresponding refinement. Conversely,
a distortion bound for the refined valuation descends to the residue field.
-/

open OAI.RingTheory.Frobenius

namespace OAI.RingTheory.LogValuation

/-- Unit lifts of a tuple in the residue field. -/
public structure UnitLifts {K ι : Type*} [Field K]
    (m : LogValuation K ValueField) (x : ι → m.Residue) (X : ι → K) : Prop where
  val_eq_zero : ∀ i, m (X i) = 0
  residue_eq : ∀ i, m.residue (X i) = x i

variable {K ι α : Type*} [Field K] [Fintype ι] [Fintype α] {p : ℕ}
variable {m v : LogValuation K ValueField} {w : LogValuation m.Residue ℝ} {R : ValueField}
variable {t : ι → K} {X : α → K} {x : α → m.Residue}

private theorem val_div_le_div {f g h : K} (hh : h ≠ 0) :
    m (f / h) ≤ m (g / h) ↔ m f ≤ m g := by
  rw [div_eq_mul_inv, div_eq_mul_inv, m.map_mul, m.map_mul,
    WithBot.add_le_add_iff_right (m.ne_bot (inv_ne_zero hh))]

private noncomputable def basisTerm (t : ι → K) (d : K) (a : ι → Fin p) : K :=
  d ^ p * pMonomial t a

private theorem ToricBasis.pMonomial_ne_zero (T : ToricBasis m t) (a : ι → Fin p) :
    pMonomial t a ≠ 0 := by
  rw [pMonomial_eq]
  exact Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (T.ne_zero i)

private theorem ToricBasis.basisTerm_ne_zero (T : ToricBasis m t) {d : K}
    (hd : d ≠ 0) (a : ι → Fin p) : basisTerm t d a ≠ 0 :=
  mul_ne_zero (pow_ne_zero _ hd) (T.pMonomial_ne_zero a)

private theorem ToricBasis.exponent_basisTerm_mod (T : ToricBasis m t)
    {d : K} {a : ι → Fin p} (hd : basisTerm t d a ≠ 0) (i : ι) :
    T.exponent (basisTerm t d a) i % (p : ℤ) = ↑(a i).val := by
  unfold basisTerm at hd ⊢
  rw [T.exponent_mul (left_ne_zero_of_mul hd) (right_ne_zero_of_mul hd), T.exponent_pow,
    pMonomial_eq, T.exponent_monomial (fun j => (a j).val), Pi.add_apply, Pi.smul_apply,
    nsmul_eq_mul, Int.mul_add_emod_self_left]
  exact Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr (a i).isLt)

private theorem basisTerm_sum_elim (t : ι → K) (X : α → K) (c : K)
    (a : ι → Fin p) (b : α → Fin p) :
    basisTerm (Sum.elim t X) c (Sum.elim a b) = basisTerm t c a * pMonomial X b := by
  rw [basisTerm, basisTerm, pMonomial_sum_elim, ← mul_assoc]

private theorem ToricBasis.basisTerm_div (T : ToricBasis m t) (X : α → K)
    (c d : K) (a : ι → Fin p) (b : α → Fin p) :
    basisTerm (Sum.elim t X) c (Sum.elim a b) / basisTerm t d a =
      pMonomial X b * (c / d) ^ p := by
  rw [basisTerm_sum_elim, mul_comm, mul_div_assoc, basisTerm, basisTerm,
    mul_div_mul_right _ _ (T.pMonomial_ne_zero a), div_pow]

namespace UnitLifts

private theorem val_pMonomial (L : UnitLifts m x X) (b : α → Fin p) :
    m (pMonomial X b) = 0 := by
  simp [pMonomial_eq, m.map_prod, L.val_eq_zero]

private theorem residue_pMonomial (L : UnitLifts m x X) (b : α → Fin p) :
    m.residue (pMonomial X b) = pMonomial x b := by
  rw [pMonomial_eq, pMonomial_eq, m.residue_prod]
  · simp only [m.residue_pow, L.residue_eq]
  intro i _
  simp [L.val_eq_zero]

private theorem residue_of_eq (L : UnitLifts m x X) (T : ToricBasis m t)
    (c d : K) (a : ι → Fin p) (b : α → Fin p) :
    m.residue (basisTerm (Sum.elim t X) c (Sum.elim a b) / basisTerm t d a) =
      m.residue (c / d) ^ p * pMonomial x b := by
  rw [T.basisTerm_div, m.residue_mul_of_eq_zero_left (L.val_pMonomial b), L.residue_pMonomial,
    m.residue_pow, mul_comm]

private theorem residue_of_ne (L : UnitLifts m x X) (T : ToricBasis m t)
    (c d : K) {a a' : ι → Fin p} (h : a' ≠ a) (b : α → Fin p) :
    m.residue (basisTerm (Sum.elim t X) c (Sum.elim a' b) / basisTerm t d a) = 0 := by
  rw [m.residue_eq_zero_iff, basisTerm_sum_elim, mul_comm, mul_div_assoc, m.map_mul,
    L.val_pMonomial, zero_add]
  intro hu
  obtain ⟨hc, hd⟩ := div_ne_zero_iff.mp (m.ne_zero_of_apply_eq_zero hu)
  have heq : m (basisTerm t c a') = m (basisTerm t d a) := by
    calc
      _ = m ((basisTerm t c a' / basisTerm t d a) * basisTerm t d a) := by rw [div_mul_cancel₀ _ hd]
      _ = _ := by rw [m.map_mul, hu, zero_add]
  refine h (funext fun i => Fin.ext (Int.ofNat_inj.mp ?_))
  rw [← T.exponent_basisTerm_mod hc, ← T.exponent_basisTerm_mod hd, T.exponent_congr heq]

variable (L : UnitLifts m x X) (T : ToricBasis m t) (hx : IsPBasis p x)

include L T hx

private theorem coeff_normalized (c : (ι ⊕ α → Fin p) → K)
    (a : ι → Fin p) (d : K)
    (h : ∀ e, m (basisTerm (Sum.elim t X) (c e) e / basisTerm t d a) ≤ 0)
    (b : α → Fin p) :
    hx.coeff (m.residue (pSum p (Sum.elim t X) c / basisTerm t d a)) b =
      m.residue (c (Sum.elim a b) / d) := by
  classical
  let f (e : ι ⊕ α → Fin p) := basisTerm (Sum.elim t X) (c e) e / basisTerm t d a
  have hsum : pSum p (Sum.elim t X) c / basisTerm t d a = ∑ e, f e := by
    simp only [f, div_eq_mul_inv, pSum_eq, basisTerm, Finset.sum_mul]
  refine congrFun ((hx.coeff_eq_iff _ (fun b => m.residue (c (Sum.elim a b) / d))).mpr ?_) b
  rw [hsum, m.residue_sum (fun e _ => h e)]
  calc
    ∑ e, m.residue (f e) = ∑ a', ∑ b', m.residue (f (Sum.elim a' b')) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow _ _ _).symm
        _ _ (fun _ => rfl)).symm
    _ = ∑ b', m.residue (f (Sum.elim a b')) :=
      Finset.sum_eq_single_of_mem a (Finset.mem_univ _) fun _ _ ha =>
        Finset.sum_eq_zero fun _ _ => L.residue_of_ne T _ _ ha _
    _ = _ := by
      rw [pSum_eq]
      exact Finset.sum_congr rfl fun _ _ => L.residue_of_eq T _ _ _ _

variable [NeZero p]

-- Reduce p-orthogonality to normalized sums g whose residue has b-th
-- Cartier coefficient one. Handles coarse and refined valuations uniformly.
private theorem orthogonalPMonomials_of_coeff_eq_one
    (hc : ∀ {f g : K}, m f < m g → v f < v g)
    (h : ∀ {g : K} {b : α → Fin p}, m g = 0 → hx.coeff (m.residue g) b = 1 →
      v (pMonomial X b) ≤ v g) :
    v.OrthogonalPMonomials p (Sum.elim t X) := by
  intro c e
  -- Choose a largest term; its size is also maximal for m.
  let term (e) := basisTerm (Sum.elim t X) (c e) e
  obtain ⟨i, hi⟩ := Finite.exists_max (fun i => v (term i))
  apply (hi e).trans
  obtain ⟨a, b, rfl⟩ : ∃ a b, Sum.elim a b = i :=
    ⟨i ∘ Sum.inl, i ∘ Sum.inr, funext fun j => by cases j <;> rfl⟩
  let d := c (Sum.elim a b)
  by_cases hd : d = 0
  · change v (basisTerm _ d _) ≤ _
    rw [basisTerm, hd, zero_pow (NeZero.ne _), zero_mul, v.map_zero]
    exact bot_le
  -- After normalization, the chosen term becomes X^b.
  let z := basisTerm t d a
  have hz : z ≠ 0 := T.basisTerm_ne_zero hd a
  have hterm : term (Sum.elim a b) / z = pMonomial X b := by
    rw [show term (Sum.elim a b) / z = pMonomial X b * (d / d) ^ p from T.basisTerm_div ..,
      div_self hd, one_pow, mul_one]
  apply (val_div_le_div hz).mp
  rw [hterm]
  -- Compute a residue Cartier coefficient of the normalized sum.
  have hbound (j) : m (term j / z) ≤ 0 := calc
    _ ≤ m (term (Sum.elim a b) / z) :=
      (val_div_le_div hz).mpr (le_of_not_gt fun ht => (hi j).not_gt (hc ht))
    _ = 0 := by rw [hterm, L.val_pMonomial]
  let g := pSum p (Sum.elim t X) c / z
  have hg : hx.coeff (m.residue g) b = 1 := calc
    _ = m.residue (d / d) := L.coeff_normalized T hx c a d hbound b
    _ = 1 := by rw [div_self hd, m.residue_one]
  refine h (m.residue_ne_zero_iff.mp ?_) hg
  intro hzero
  rw [hzero, hx.coeff_zero, Pi.zero_apply] at hg
  exact zero_ne_one hg

/-- The tuple `(t,X)` is p-orthogonal at the coarse valuation. -/
public theorem orthogonalPMonomials : m.OrthogonalPMonomials p (Sum.elim t X) :=
  L.orthogonalPMonomials_of_coeff_eq_one T hx (fun h => h)
    (fun hg _ => le_of_eq ((L.val_pMonomial _).trans hg.symm))

/-- The tuple `(t,X)` is p-independent. -/
public theorem isPIndependent [IsFrobeniusExponent K p] : IsPIndependent p (Sum.elim t X) :=
  (L.orthogonalPMonomials T hx).independent (by
    rintro (i|i)
    · exact T.ne_zero i
    · exact m.ne_zero_of_apply_eq_zero (L.val_eq_zero i))

/-- p-orthogonality ascends from the residual valuation. -/
public theorem orthogonalPMonomials_refinement (H : v.Refines m R w)
    (orth : w.OrthogonalPMonomials p x) :
    v.OrthogonalPMonomials p (Sum.elim t X) := by
  apply L.orthogonalPMonomials_of_coeff_eq_one T hx H.lt_of_coarse_lt
  intro g b hg hc
  have h := orth.coeff hx (m.residue g) b
  rw [hc, one_pow, one_mul, ← L.residue_pMonomial] at h
  have hi := H.le_add_iff_residue_le_add (L.val_pMonomial b) hg 0
  rw [zero_smul, WithBot.coe_zero, WithBot.coe_zero, add_zero, add_zero] at hi
  exact hi.mpr h

/-- The coefficient with zero toric exponent specializes to the corresponding
coefficient of the residue. -/
public theorem residue_coeff (hX : IsPBasis p (Sum.elim t X)) {f : K} (hf : m f ≤ 0)
    (e : α → Fin p) :
    m (hX.coeff f (Sum.elim 0 e)) ≤ 0 ∧
      m.residue (hX.coeff f (Sum.elim 0 e)) = hx.coeff (m.residue f) e := by
  have h (j) := ((L.orthogonalPMonomials T hx).coeff hX f j).trans hf
  constructor
  · specialize h (Sum.elim 0 e)
    rwa [pMonomial_sum_elim, pMonomial_zero, one_mul, m.map_mul, L.val_pMonomial, add_zero,
      m.map_pow, nsmul_nonpos_iff (NeZero.ne _)] at h
  · have hz : basisTerm t 1 (0 : ι → Fin p) = 1 := by simp [basisTerm]
    have hres := L.coeff_normalized T hx (hX.coeff f) 0 1
      (fun j => by rw [hz, div_one]; exact h j) e
    rw [hz, hX.pSum_coeff, div_one, div_one] at hres
    exact hres.symm

/-- Bounded loss descends from the refined to the residual valuation. -/
public theorem residue_coeff_le (H : v.Refines m R w) (hX : IsPBasis p (Sum.elim t X))
    {C : ℝ}
    (h : ∀ f e, v (hX.coeff f e ^ p * pMonomial (Sum.elim t X) e) ≤ v f + ↑(C • R))
    (f : m.Residue) (e : α → Fin p) :
    w (hx.coeff f e ^ p * pMonomial x e) ≤ w f + ↑C := by
  by_cases hf : f = 0
  · simp [hf, NeZero.ne]
  obtain ⟨g, hg, rfl⟩ := m.exists_residue_ne hf
  rw [← (L.residue_coeff T hx hX hg.le e).2, ← L.residue_pMonomial, ← m.residue_pow,
    mul_comm, ← m.residue_mul_of_eq_zero_left (L.val_pMonomial e), mul_comm]
  by_cases hu : m (hX.coeff g (Sum.elim 0 e) ^ p * pMonomial X e) = 0
  · apply (H.le_add_iff_residue_le_add hu hg C).mp
    simpa only [pMonomial_sum_elim, pMonomial_zero, one_mul] using h g (Sum.elim 0 e)
  · rw [m.residue_eq_zero_iff.mpr hu, w.map_zero]
    exact bot_le

end UnitLifts
end OAI.RingTheory.LogValuation
