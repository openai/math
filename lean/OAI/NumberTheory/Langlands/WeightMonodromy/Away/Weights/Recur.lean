module

public import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Attainment
public import OAI.NumberTheory.Langlands.WeightMonodromy.Frequency.Recurrence
public import OAI.NumberTheory.Langlands.TraceAPI
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.Loud
import OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights.StableRoots

/-!
# Attainment from the fixed-prime recurrence theorem
-/

noncomputable section

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights

set_option autoImplicit false

open Module Frequency Polynomial Real

lemma expand_char {k G : Type} [Field k] [Group G]
    (Y : FRep k G) (x : G) (q : ℤ[X]) (div : Y.charpoly x ∣ q.map (algebraMap ℤ k)) :
    ∃ (r : ℕ) (A B : G → Fin r → k),
      (∀ g h, Y.char (h * g⁻¹) = ∑ i, A h i * B g i) ∧
      (∀ i h, ∑ n ∈ q.support, q.coeff n * A (x ^ n * h) i = 0) := by
  let b := finBasis k (End k Y)
  refine ⟨_, fun h i => b.coord i (Y.ρ h),
    fun g i => LinearMap.trace k Y (b i * Y.ρ (g⁻¹)), fun g h => ?_, fun i h => ?_⟩
  · rw [FRep.char, map_mul]
    conv_lhs => rw [← b.sum_repr (Y.ρ h), Finset.sum_mul, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_mul_assoc, map_smul]
    rfl
  · have z : aeval (Y.ρ x) q = 0 := by
      obtain ⟨p,e⟩ := div
      rw [← aeval_map_algebraMap k, e, map_mul, FRep.charpoly,
        LinearMap.aeval_self_charpoly, zero_mul]
    have f := congrArg (fun t => b.coord i (t * Y.ρ h)) z
    rw [q.as_sum_support_C_mul_X_pow] at f
    simp only [map_sum, Finset.sum_mul, map_mul, map_pow, aeval_X, aeval_C,
      ← Algebra.smul_def, smul_mul_assoc, map_zsmul, zero_mul, map_zero] at f
    simpa [map_mul, map_pow, zsmul_eq_mul] using f

/-- A monic rational-integer polynomial covering a multiset of algebraic
integers with multiplicity, with roots coming from the multiset by conjugacy. -/
lemma cover {k : Type} [Field k] [CharZero k] (s : Multiset k)
    (h : ∀ x ∈ s, IsIntegral ℤ x) :
    ∃ q : ℤ[X], q.Monic ∧
      (s.map (fun x => X - C x)).prod ∣ q.map (algebraMap ℤ k) ∧
      ∀ z : ℂ, aeval z q = 0 → ∃ x ∈ s, aeval z (minpoly ℚ x) = 0 := by
  induction s using Multiset.induction with
  | empty => exact ⟨1,monic_one,by simp,by simp⟩
  | cons x s ih =>
    have i := h x (Multiset.mem_cons_self ..)
    obtain ⟨q,m,d,a⟩ := ih (fun y hy => h y (Multiset.mem_cons_of_mem hy))
    refine ⟨_,(minpoly.monic i).mul m,?_,fun z hz => ?_⟩
    · rw [Polynomial.map_mul, Multiset.map_cons, Multiset.prod_cons]
      apply mul_dvd_mul _ d
      rw [dvd_iff_isRoot, IsRoot, eval_map_algebraMap]
      exact minpoly.aeval ..
    · rw [_root_.map_mul, mul_eq_zero] at hz
      rcases hz with root|root
      · have eq := minpoly.isIntegrallyClosed_eq_field_fractions ℚ k i
        change minpoly ℚ x = _ at eq
        exact ⟨_,Multiset.mem_cons_self ..,by rwa [eq,aeval_map_algebraMap]⟩
      · obtain ⟨y,hy,e⟩ := a z root
        exact ⟨_,Multiset.mem_cons_of_mem hy,e⟩

public theorem attain [RecognitionTheorem] (R : MonicR) : Attainment := by
  intro p hp Y ι E β h hb v hv
  obtain ⟨q,m,D,n⟩ := cover _ (h.integral v hv)
  have d : Y.charpoly v.aFrob ∣ q.map (algebraMap ℤ (QpBar p)) := by
    rw [(IsAlgClosed.splits _).eq_prod_roots_of_monic (show (Y.charpoly v.aFrob).Monic from
      LinearMap.charpoly_monic _)]
    exact D
  obtain ⟨σ,a,sharp⟩ := loud h hb
  obtain ⟨r,A,B,e,f⟩ := expand_char Y _ _ d
  have := h.finite
  have : NumberField E := ⟨⟩
  obtain ⟨z,z',hz,hz',prod⟩ := R p _ E _ σ a _ sharp r A B e v (unram_char hv) q m f
  obtain ⟨x,hx,ex⟩ := n _ hz
  obtain ⟨y,hy,ey⟩ := n _ hz'
  have eq : ‖z‖ = (v.q : ℝ)^β := by
    apply le_antisymm ((h.bound v hv _ hx).2 _ ex)
    have vp : (0 : ℝ) < v.q := by exact_mod_cast v.q_pos
    apply le_of_mul_le_mul_right _ (rpow_pos_of_pos vp β)
    calc
      _ ≤ ‖z‖ * ‖z'‖ := by
        rw [← norm_mul, prod, Complex.norm_real, Real.norm_eq_abs, two_mul, Real.rpow_add vp]
        exact le_abs_self _
      _ ≤ _ := mul_le_mul_of_nonneg_left ((h.bound v hv _ hy).2 _ ey) (norm_nonneg _)
  obtain ⟨s,-,e⟩ := h.stable hv
  obtain ⟨c,-,rfl⟩ := Multiset.mem_map.mp (e.symm ▸ hx)
  change aeval z (minpoly ℚ (ι c)) = 0 at ex
  rw [show minpoly ℚ (ι c) = minpoly ℚ c from minpoly.algHom_eq
    (ι.toRatAlgHom) ι.injective c] at ex
  obtain ⟨τ,rfl⟩ := IntermediateField.exists_algHom_of_splits_of_aeval
    (fun _ => ⟨(Algebra.IsAlgebraic.isAlgebraic _).isIntegral, IsAlgClosed.splits _⟩) ex
  exact ⟨c,hx,τ.toRingHom,eq⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Away.Weights
