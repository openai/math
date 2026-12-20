module

public import OAI.Analysis.Nonarchimedean.Reduction.ZeroExtension
public import OAI.RingTheory.Frobenius.ExtendBasis
public import OAI.RingTheory.Frobenius.MonomialBound

/-!
# Orthonormal p-bases and reduction

In an ultrametric field of characteristic `p`, a tuple of norm-one elements has
orthogonal p-monomials if and only if its residue tuple is p-independent. An
orthonormal p-basis consequently reduces to a p-basis of the residue field.
When the two p-ranks agree and are finite, a lift of a residue p-basis is
orthonormal. The reduction map used here is extended by zero outside the unit ball.
-/

open OAI.Analysis.Nonarchimedean OAI.Analysis.Nonarchimedean.Reduction

@[expose] public section

namespace OAI.RingTheory.Frobenius

section Norm

variable {ι : Type*} [Finite ι] {p : ℕ} {K : Type*} [NormedField K]

/-- A p-basis of elements of norm one whose p-monomial expansions have distortion one. -/
structure IsOrthonormalPBasis (p : ℕ) (x : ι → K) : Prop where
  pBasis : IsPBasis p x
  bound : PMonomialBound p x 1
  unit : ∀ i, ‖x i‖ = 1

variable {x : ι → K}

theorem norm_pMonomial_eq_one (hx : ∀ i, ‖x i‖ = 1) (e : ι → Fin p) :
    ‖pMonomial x e‖ = 1 := by
  rw [norm_pMonomial, (show (fun i ↦ ‖x i‖) = 1 from funext hx), pMonomial_one]

theorem norm_pMonomial_le_one (hx : ∀ i, ‖x i‖ ≤ 1) (e : ι → Fin p) :
    ‖pMonomial x e‖ ≤ 1 :=
  (norm_pMonomial_le (r := 1) (le_of_eq norm_one) hx e).trans_eq (pMonomial_one _)

theorem norm_pSum_le [IsUltrametricDist K] (hx : ∀ i, ‖x i‖ ≤ 1)
    {c : (ι → Fin p) → K} {r : ℝ} (hr : 0 ≤ r) (hc : ∀ e, ‖c e‖ ^ p ≤ r) :
    ‖pSum p x c‖ ≤ r := by
  let := Fintype.ofFinite (ι → Fin p)
  rw [pSum_eq]
  refine Ultrametric.sum hr (fun e _ ↦ ?_)
  rw [norm_mul, norm_pow]
  exact (mul_le_mul (hc e) (norm_pMonomial_le_one hx e) (norm_nonneg _) hr).trans_eq
    (mul_one r)

theorem norm_pSum_le_one [IsUltrametricDist K] (hx : ∀ i, ‖x i‖ ≤ 1)
    {c : (ι → Fin p) → K} (hc : ∀ e, ‖c e‖ ≤ 1) :
    ‖pSum p x c‖ ≤ 1 :=
  norm_pSum_le hx zero_le_one (fun e ↦ pow_le_one₀ (norm_nonneg _) (hc e))

theorem le_norm_pSum (hx : ∀ i, ‖x i‖ = 1) (h : PMonomialBound p x 1)
    (c : (ι → Fin p) → K) (e : ι → Fin p) :
    ‖c e‖ ^ p ≤ ‖pSum p x c‖ := by
  simpa only [norm_mul, norm_pow, norm_pMonomial_eq_one hx, mul_one, one_mul] using h c e

theorem IsOrthonormalPBasis.coeff_bound (h : IsOrthonormalPBasis p x) (a : K) (e : ι → Fin p) :
    ‖h.pBasis.coeff a e‖ ^ p ≤ ‖a‖ := by
  simpa only [h.pBasis.pSum_coeff] using le_norm_pSum h.unit h.bound (h.pBasis.coeff a) e

theorem IsOrthonormalPBasis.coeff_le_one [NeZero p] (h : IsOrthonormalPBasis p x)
    {a : K} (ha : ‖a‖ ≤ 1) (e : ι → Fin p) :
    ‖h.pBasis.coeff a e‖ ≤ 1 := by
  by_contra! h'
  exact ((h.coeff_bound _ e).trans ha).not_gt (one_lt_pow₀ h' (NeZero.ne _))

end Norm

/-! ## Reduction and p-rank -/

variable {ι : Type*} [Finite ι] {p : ℕ}

section Ring
variable {R : Type*} [SeminormedCommRing R] [IsUltrametricDist R] [NormOneLeOne R]
variable {x : ι → R}

theorem residue_pMonomial (hx : ∀ i, ‖x i‖ ≤ 1) (e : ι → Fin p) :
    residue (pMonomial x e) = pMonomial (fun i ↦ residue (x i)) e := by
  let y : ι → UnitBall R := fun i ↦ ⟨x i, hx i⟩
  change residue (pMonomial (fun i ↦ UnitBall.coe (y i)) e) =
    pMonomial (fun i ↦ residue (y i : R)) e
  rw [← map_pMonomial]
  simp only [UnitBall.coe_apply, residue_coe]
  rw [map_pMonomial]

theorem residue_pSum (hx : ∀ i, ‖x i‖ ≤ 1) {c : (ι → Fin p) → R} (hc : ∀ e, ‖c e‖ ≤ 1) :
    residue (pSum p x c) = pSum p (fun i ↦ residue (x i)) (fun e ↦ residue (c e)) := by
  let y : ι → UnitBall R := fun i ↦ ⟨x i, hx i⟩
  let b : (ι → Fin p) → UnitBall R := fun e ↦ ⟨c e, hc e⟩
  change residue (pSum p (fun i ↦ UnitBall.coe (y i)) (fun e ↦ UnitBall.coe (b e))) =
    pSum p (fun i ↦ residue (y i : R)) (fun e ↦ residue (b e : R))
  rw [← map_pSum]
  simp only [UnitBall.coe_apply, residue_coe]
  rw [map_pSum]

end Ring

variable {K : Type*} [NormedField K] [IsUltrametricDist K] {x : ι → K}

theorem pMonomialBound_of_integral_of_residue [NeZero p] (hx : ∀ i, ‖x i‖ ≤ 1)
    (h : IsPIndependent p (fun i ↦ residue (x i))) : PMonomialBound p x 1 := by
  intro c e
  rw [one_mul, norm_mul, norm_pow]
  refine (mul_le_of_le_one_right (by positivity) (norm_pMonomial_le_one hx e)).trans ?_
  obtain ⟨d, hd⟩ := Finite.exists_max (fun e ↦ ‖c e‖)
  refine (pow_le_pow_left₀ (norm_nonneg _) (hd e) p).trans ?_
  by_cases hd0 : c d = 0
  · simp [hd0, NeZero.ne p]
  let b i := c i / c d
  have hb (i) : ‖b i‖ ≤ 1 := by
    unfold b
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hd0)).mpr (hd i)
  have hsum : ‖pSum p x b‖ = 1 := by
    apply residue_ne_zero.mp
    rw [residue_pSum hx hb]
    intro heq
    have := congrFun (h (heq.trans (pSum_zero _ _).symm)) d
    simp [b, hd0] at this
  have eq : pSum p x c = pSum p x (c d • b) :=
    congrArg _ (funext fun _ ↦ (mul_div_cancel₀ _ hd0).symm)
  rw [eq, pSum_smul, norm_mul, norm_pow, hsum, mul_one]

theorem norm_eq_one_of_independent_residues [Fact (1 < p)]
    (h : IsPIndependent p (fun i ↦ residue (x i))) (i : ι) : ‖x i‖ = 1 :=
  residue_ne_zero.mp (h.ne_zero i)

theorem pMonomialBound_of_residue [Fact (1 < p)]
    (h : IsPIndependent p (fun i ↦ residue (x i))) : PMonomialBound p x 1 :=
  pMonomialBound_of_integral_of_residue (fun i ↦ (norm_eq_one_of_independent_residues h i).le) h

theorem isPIndependent_of_residue [Fact (1 < p)] [IsFrobeniusExponent K p]
    (h : IsPIndependent p (fun i ↦ residue (x i))) : IsPIndependent p x :=
  (pMonomialBound_of_residue h).independent
    (fun i ↦ norm_ne_zero_iff.mp (by simp [norm_eq_one_of_independent_residues h i]))

theorem PMonomialBound.isPIndependent_residue
    [NeZero p] [IsFrobeniusExponent K p]
    (h : PMonomialBound p x 1) (hx : ∀ i, ‖x i‖ = 1) :
    IsPIndependent p (fun i ↦ residue (x i)) := by
  intro a b heq
  choose c hc hc' using (fun e ↦ exists_residue (a e))
  choose d hd hd' using (fun e ↦ exists_residue (b e))
  rw [← funext hc', ← funext hd'] at heq ⊢
  have hx' (i) := (hx i).le
  rw [← residue_pSum hx' hc, ← residue_pSum hx' hd,
    residue_eq_residue (norm_pSum_le_one hx' hc) (norm_pSum_le_one hx' hd),
    ← pSum_sub] at heq
  funext e
  apply (residue_eq_residue (hc e) (hd e)).mpr
  by_contra! h'
  exact ((one_le_pow₀ h').trans (le_norm_pSum hx h (c - d) e)).not_gt heq

theorem IsOrthonormalPBasis.residue [NeZero p] [IsFrobeniusExponent K p]
    (h : IsOrthonormalPBasis p x) :
    IsPBasis p (fun i ↦ residue (x i)) := by
  refine ⟨h.bound.isPIndependent_residue h.unit, ?_⟩
  intro a
  obtain ⟨b, hb, rfl⟩ := exists_residue a
  refine ⟨fun e ↦ OAI.Analysis.Nonarchimedean.Reduction.residue (h.pBasis.coeff b e), ?_⟩
  rw [← residue_pSum (fun i ↦ (h.unit i).le) (h.coeff_le_one hb), h.pBasis.pSum_coeff]

variable [Fact p.Prime] [CharP K p]

theorem IsOrthonormalPBasis.pow (h : IsOrthonormalPBasis p x) (n : ℕ) :
    IsOrthonormalPBasis (p ^ n) x :=
  ⟨h.pBasis.pow n, pMonomialBound_of_integral_of_residue (fun i ↦ (h.unit i).le)
    (h.residue.pow n).independent, h.unit⟩

theorem isOrthonormalPBasis_of_residue
    (h : IsPIndependent p (fun i ↦ residue (x i))) (hr : pRank p K ≤ Nat.card ι) :
    IsOrthonormalPBasis p x :=
  ⟨(isPIndependent_of_residue h).isPBasis hr, pMonomialBound_of_residue h,
    norm_eq_one_of_independent_residues h⟩

variable (p K) in
theorem pRank_residue_le : pRank p (ResidueRing K) ≤ pRank p K := by
  refine pRank_le_iff.mpr (fun n y hy ↦ ?_)
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  simpa only [Nat.card_fin] using (isPIndependent_of_residue hy).card_le_pRank

theorem exists_isOrthonormalPBasis {n : ℕ} (h : pRank p K = n) (hr : pRank p (ResidueRing K) = n) :
    ∃ x : Fin n → K, IsOrthonormalPBasis p x := by
  obtain ⟨y, hy⟩ := exists_isPBasis hr
  choose x _ hx using (fun i ↦ exists_residue (y i))
  rw [← funext hx] at hy
  exact ⟨x, isOrthonormalPBasis_of_residue hy.independent (by rw [h, Nat.card_fin])⟩

end OAI.RingTheory.Frobenius
