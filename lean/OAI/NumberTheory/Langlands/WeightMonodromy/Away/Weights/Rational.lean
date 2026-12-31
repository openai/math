module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Attainment
public import OAI.NumberTheory.Langlands.PlacesRational
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Six

/-!
# Rationality and a single pure root
-/

@[expose] public section

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open _root_.Filter

variable {p : ℕ} [Fact p.Prime]
    {X : FRep (QpBar p) (AbsGal ℚ)} {ι : AlgClosure ℚ →+* QpBar p}
    {E : IntermediateField ℚ (AlgClosure ℚ)} {β : ℝ}

theorem Extremal.good (h : Extremal X ι E β) : ∀ᶠ v in cofinite, X.BigGood v := by
  filter_upwards [h.finitelyRamified] with v hv w hw
  have := FinPlace.p_injective (Subtype.ext hw); subst w
  exact ⟨v.absRamIdx_rat,hv⟩

/-- Denominator-cleared exponent. -/
structure Fraction (β : ℝ) where
  d : ℕ
  n : ℕ
  pos : 0 < d
  eq : β * d = n

theorem Fraction.clear (f : Fraction β) {x : ℝ} (hx : 0 ≤ x) :
    (x ^ β) ^ f.d = x ^ f.n := by rw [← Real.rpow_mul_natCast hx, f.eq, Real.rpow_natCast]

variable {v : FinPlace ℚ}

open scoped ComplexConjugate

theorem integral_image {K L : Type*} [Field K] [Field L] (σ : K →+* L) (x : K) :
    IsIntegral ℤ (σ x) ↔ IsIntegral ℤ x :=
  isIntegral_algHom_iff (RingHom.toIntAlgHom σ) σ.injective

theorem integral_pair (h : Extremal X ι E β) (hv : X.BigGood v) (t : Hits X ι β v) :
    IsIntegral ℤ (((v.q : ℝ) ^ (2*β) : ℝ) : ℂ) := by
  obtain ⟨a,ha,σ,eq⟩ := t
  have i := (integral_image ι a).mp (h.integral v hv _ ha)
  rw [two_mul, Real.rpow_add (by exact_mod_cast v.q_pos), ← sq, ← eq, Complex.ofReal_pow,
    ← Complex.mul_conj']
  exact ((integral_image σ _).mpr i).mul ((integral_image ((starRingEnd ℂ).comp σ) _).mpr i)

theorem rational (att : Attainment) (h : Extremal X ι E β) (hb : 0 < β) :
    Nonempty (Fraction β) := by
  let s := {v | X.BigGood v}
  have hs : s ∈ cofinite := h.good
  have : Infinite s :=
    Set.infinite_coe_iff.mpr fun hf => (Filter.nonempty_of_mem (inter_mem hs hf.compl_mem_cofinite)).ne_empty
      (Set.inter_compl_self _)
  let g (i : Fin 3) := Infinite.natEmbedding s i
  let q i := (g i).val.p.val
  have hi : Function.Injective q := fun _ _ e =>
    Fin.ext ((Infinite.natEmbedding s).injective (Subtype.ext (FinPlace.p_injective (Subtype.ext e))))
  have hint (i) : IsIntegral ℤ (((q i : ℝ) ^ (2*β) : ℝ) : ℂ) := by
    simpa using integral_pair h (g i).property (att h hb _ (g i).property)
  obtain ⟨z,hz⟩ := Six.six (fun i => (g i).val.p.property) hi hint
  have hn : (z.num : ℝ) / z.den = 2*β := by rw [← hz]; exact_mod_cast z.num_div_den
  have hd : (0 : ℝ) < z.den := by exact_mod_cast z.den_pos
  rw [div_eq_iff hd.ne'] at hn
  have hp : (0 : ℝ) ≤ z.num := by rw [hn]; positivity
  refine ⟨2*z.den, z.num.toNat, Nat.mul_pos (by decide) z.den_pos, ?_⟩
  rw [← Int.cast_natCast (R := ℝ) z.num.toNat, Int.toNat_of_nonneg (by exact_mod_cast hp), hn]
  push_cast
  ring

theorem conjugation (σ : AlgClosure ℚ →+* ℂ) :
    ∃ c : AbsGal ℚ, ∀ x, σ (c x) = conj (σ x) := by
  let := σ.toAlgebra
  let C := Complex.conjAe.restrictScalars ℚ
  exact ⟨C.restrictNormal _, C.restrictNormal_commutes _⟩

theorem pure_root (h : Extremal X ι E β) (f : Fraction β)
    (hv : X.BigGood v) (t : Hits X ι β v) :
    ∃ a, ι a ∈ X.aFrobRoots v ∧ HasAllNorm a ((v.q : ℝ) ^ β) := by
  obtain ⟨a,ha,σ,eq⟩ := t
  obtain ⟨c,hc⟩ := conjugation σ
  have b := (allNormLe_map_iff ι).mp (h.bound v hv _ ha)
  have qp : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
  have pair : HasAllNorm (a * c a) (((v.q : ℝ) ^ β) ^ 2) := by
    apply HasAllNorm.of_pow f.pos (by positivity)
    have : (a * c a) ^ f.d = ((v.q : AlgClosure ℚ)^f.n)^2 := by
      apply σ.injective
      rw [map_pow, map_mul, hc, Complex.mul_conj', eq, pow_right_comm,
        ← Complex.ofReal_pow, f.clear qp.le]
      simp
    rw [this, pow_right_comm _ 2 f.d, f.clear qp.le]
    exact ((hasAllNorm_natCast _).pow _).pow _
  have : @Algebra.IsAlgebraic ℚ (AlgClosure ℚ) _ _ DivisionRing.toRatAlgebra :=
    (inferInstance : Algebra.IsAlgebraic ℚ (AlgClosure ℚ))
  refine ⟨a,ha,hasAllNorm_iff.mpr fun τ => le_antisymm ((b.map τ).norm_le) ?_⟩
  apply le_of_mul_le_mul_right _ (Real.rpow_pos_of_pos qp β)
  rw [← sq, ← (pair.map τ).norm, map_mul, norm_mul]
  gcongr
  exact ((b.map c).map τ).norm_le

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
