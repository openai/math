module

public import OAI.NumberTheory.ShaFiniteness.Adelic.CRT
public import OAI.NumberTheory.ShaFiniteness.Adelic.Small
public import OAI.NumberTheory.ShaFiniteness.Adelic.Discriminant

/-!
# Pigeonhole version of the colength estimate

At `p` we can impose a family of local conditions to precision `p^k` on
`r` coefficients in a number field. We ask for a nonzero coefficient
vector with log house
`adelicCost + (#conditions / r) * k * log p + log [K:ℚ] + ...`.

Key point: for each condition, the local evaluations together can be
approximated by a global algebraic integer; it suffices to collide on its
integral coordinates modulo `p^k`. Pigeonhole on a coefficient box in
a small spanning family.
-/

@[expose] public section

noncomputable section

open OAI.NumberTheory.RankCircuits Real Module
open NumberField
namespace OAI.NumberTheory.ShaFiniteness

variable {p : Nat.Primes}

/-- Approximate representative-place local integers by one global integer. -/
theorem approx_int (K : Amb) [NumberField K] (f : Pad p → ℂ)
    (hf : ∀ e, IsRep K e → f e ∈ K ⊔ padQ e)
    (hf' : ∀ e, IsRep K e → ‖e (f e)‖ ≤ 1)
    (r : ℝ) (hr : 0 < r) :
    ∃ x : 𝓞 K, ∀ e, IsRep K e → ‖e ((x : K) - f e)‖ < r := by
  have hac (v : AbsoluteValue K ℝ) :
      ∃ y : K, v y ≤ 1 ∧ ∀ e : Pad p, IsRep K e → padV K e = v →
        ‖e (y - f e)‖ < r := by
    by_cases hv : ∃ e : Pad p, IsRep K e ∧ padV K e = v
    · obtain ⟨e,he,rfl⟩ := hv
      obtain ⟨y,hy⟩ := padApprox K e (hf e he) (show 0 < min r 1 from lt_min hr zero_lt_one)
      refine ⟨y, ?_, fun d hd hdv => ?_⟩
      · change ‖e (y : ℂ)‖ ≤ 1
        rw [← sub_add_cancel (y : ℂ) (f e), map_add]
        exact (IsUltrametricDist.norm_add_le_max ..).trans
          (max_le ((lt_min_iff.mp hy).2.le) (hf' e he))
      · rw [hd.unique he hdv]
        exact (lt_min_iff.mp hy).1
    · exact ⟨0, by simp, fun e he hev => (hv ⟨e,he,hev⟩).elim⟩
  choose y hy hyv using hac
  obtain ⟨x,hx⟩ := weak_int (fun v : FinEmb K p => y (padAV v))
    (fun _ _ h => congrArg y h) (fun v => hy (padAV v)) (fun _ => r) (fun _ => hr)
  refine ⟨x,fun e he => ?_⟩
  rw [← sub_add_sub_cancel _ (y (padV K e) : ℂ) (f e), map_add]
  apply lt_of_le_of_lt (IsUltrametricDist.norm_add_le_max ..)
  refine max_lt ?_ (hyv _ e he rfl)
  rw [map_sub]
  exact hx (padRes K e)

private theorem norm_int_sub_le (K : Amb) [NumberField K] (k : ℕ) (e : Pad p)
    (x y : 𝓞 K)
    (h : ∀ i,
      ((RingOfIntegers.basis K).equivFun x i : ZMod (p.val ^ k)) =
      ((RingOfIntegers.basis K).equivFun y i : ZMod (p.val ^ k))) :
    ‖e ((x : K) - (y : K))‖ ≤ (p.val : ℝ)⁻¹ ^ k := by
  let b := (RingOfIntegers.basis K).equivFun
  have hz : ∀ i, ∃ z, b x i - b y i = ((p.val ^ k : ℕ) : ℤ) * z := fun i =>
    (ZMod.intCast_eq_intCast_iff_dvd_sub ..).mp (h i).symm
  choose z hz using hz
  have he : x - y = ((p.val ^ k : ℕ) : ℤ) • b.symm z := by
    apply b.injective
    rw [map_sub, map_smul, b.apply_symm_apply]
    exact funext hz
  change ‖padRes K e (algebraMap (𝓞 K) K (x-y))‖ ≤ _
  rw [he, zsmul_eq_mul, Int.cast_natCast, map_mul, map_mul, map_natCast, map_natCast,
    Nat.cast_pow, norm_mul, norm_pow, cp_norm_p]
  exact mul_le_of_le_one_right (by positivity) (finEmb_norm_le_one ..)

/-- Pigeonhole local evaluations at all representative places simultaneously. -/
theorem local_collision (K : Amb) [NumberField K] (k : ℕ)
    {α ι : Type*} [Fintype α] [Fintype ι] (f : α → ι → Pad p → ℂ)
    (hf : ∀ a i e, IsRep K e → f a i e ∈ K ⊔ padQ e)
    (hf' : ∀ a i e, IsRep K e → ‖e (f a i e)‖ ≤ 1)
    (hc : p.val ^ (k * finrank ℚ K * Fintype.card ι) < Fintype.card α) :
    ∃ a b, a ≠ b ∧ ∀ i e, IsRep K e →
      ‖e (f a i e - f b i e)‖ ≤ (p.val : ℝ)⁻¹ ^ k := by
  classical
  have hp : 0 < p.val := p.property.pos
  have : NeZero (p.val ^ k) := ⟨by positivity⟩
  choose x hx using fun a i => approx_int K (f a i) (hf a i) (hf' a i)
    ((p.val : ℝ)⁻¹ ^ k) (by positivity)
  obtain ⟨a,b,hab,h⟩ := Fintype.exists_ne_map_eq_of_card_lt (fun a i j =>
    ((RingOfIntegers.basis K).equivFun (x a i) j : ZMod (p.val ^ k))) (by
      rw [Fintype.card_fun, Fintype.card_fun, ZMod.card,
        ← finrank_eq_card_basis (integralBasis K), ← pow_mul, ← pow_mul, ← mul_assoc]
      exact hc)
  refine ⟨a,b,hab,fun i e he => ?_⟩
  rw [← sub_add_sub_cancel _ ((x a i : K) : ℂ) (f b i e),
    ← sub_add_sub_cancel ((x a i : K) : ℂ) ((x b i : K) : ℂ) (f b i e), map_add, map_add]
  refine (IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_
    ((IsUltrametricDist.norm_add_le_max ..).trans (max_le ?_ (hx b i e he).le)))
  · rw [← neg_sub, map_neg, norm_neg]
    exact (hx a i e he).le
  · exact norm_int_sub_le K k e _ _ (fun j => congrFun (congrFun h i) j)

open Divisor

/-- An injective box of integral elements with bounded house. -/
theorem coefficient_box (K : Type) [Field K] [NumberField K] (M : ℕ) (hM : 0 < M) :
    ∃ x : (Fin (finrank ℚ K) → Fin M) → K,
      Function.Injective x ∧ ∀ v,
        (arch (log M + (adelicCost K+1) + log (finrank ℚ K))).Cost (x v) := by
  obtain ⟨b,hb⟩ := exists_basis_subset (Module.finBasis ℚ K) (small_span K)
  change ∀ i, (arch _).Cost (b i) at hb
  refine ⟨fun v => b.equivFun.symm fun i => ↑(v i).val, ?_, fun v => ?_⟩
  · intro v w h
    funext i
    exact Fin.ext (Nat.cast_inj (R := ℚ) |>.mp (congrFun (b.equivFun.symm.injective h) i))
  · beta_reduce
    rw [Basis.equivFun_symm_apply, map_add, map_add]
    have hc (i : Fin (finrank ℚ K)) : (arch (log M)).Cost ((v i).val : K) := by
      refine cost_arch.mpr ⟨isIntegral_natCast _, fun σ => ?_⟩
      rw [map_natCast, Complex.norm_natCast, exp_log (Nat.cast_pos.mpr hM)]
      exact Nat.cast_le.mpr (v i).isLt.le
    have hv := cost_sum Finset.univ _ (fun i _ => (hc i).mul (hb i))
    simpa only [Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul, nsmul_eq_mul] using hv

/-- Obtain small nonzero coefficients meeting additive local conditions. -/
theorem local_samples (K : Amb) [NumberField K] (k m : ℕ)
    {ι κ : Type*} [Fintype ι] [Fintype κ]
    (f : (κ → K) → ι → Pad p → ℂ)
    (hsub : ∀ a b i e, f (a - b) i e = f a i e - f b i e)
    (hf : ∀ a i e, IsRep K e → f a i e ∈ K ⊔ padQ e)
    (hf' : ∀ a i e, IsRep K e → (∀ j, ‖e (a j)‖ ≤ 1) → ‖e (f a i e)‖ ≤ 1)
    (hm : k * Fintype.card ι < m * Fintype.card κ) :
    ∃ a : κ → K, a ≠ 0 ∧
      (∀ j, (arch (m*log p.val + (adelicCost K+1) + log (finrank ℚ K) + log 2)).Cost (a j)) ∧
      ∀ i e, IsRep K e → ‖e (f a i e)‖ ≤ (p.val : ℝ)⁻¹ ^ k := by
  classical
  obtain ⟨x,xi,hx⟩ := coefficient_box K (p.val ^ m) (pow_pos p.property.pos m)
  rw [Nat.cast_pow, log_pow] at hx
  obtain ⟨v,w,hvw,h⟩ := local_collision K k
    (fun v : κ → Fin (finrank ℚ K) → Fin (p.val ^ m) => f (x ∘ v))
    (fun v => hf _) (fun v i e he => hf' _ i e he (fun j => by
      have t := hx (v j) (.fin ⟨_,padRes K e⟩)
      rw [arch_fin, exp_zero] at t
      exact t)) (by
        rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
          ← pow_mul, ← pow_mul, ← mul_assoc, mul_right_comm k, mul_right_comm m]
        exact pow_lt_pow_right₀ p.property.one_lt
          (Nat.mul_lt_mul_of_pos_right hm finrank_pos))
  refine ⟨x ∘ v - x ∘ w, ?_, fun j => ?_, fun i e he => ?_⟩
  · intro ht
    exact hvw (funext fun j => xi (congrFun (sub_eq_zero.mp ht) j))
  · rw [map_add, Pi.sub_apply, sub_eq_add_neg]
    exact (hx _).add (by rw [cost_neg]; exact hx _)
  · rw [hsub]
    exact h i e he

end OAI.NumberTheory.ShaFiniteness
