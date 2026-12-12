module

public import OAI.NumberTheory.Transcendence.Modularity.Volume.GrowthJet
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.FreeModule.Finite.Quotient

import Mathlib.RingTheory.KrullDimension.PID

/-! # Determinants to lengths

The PID cokernel formula via Smith form, compare Mathlib
`LinearAlgebra/FreeModule/Finite/CardQuotient` (cardinality over ℤ).
Consequences for the diamond jet estimate.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.Volume.Growth

variable {O A : Type*} [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]

open Module Submodule

/-- Length of cokernel = order of determinant. -/
theorem length_coker [AddCommGroup A] [Module O A] [Free O A] [Module.Finite O A]
    (f : A →ₗ[O] A) (hf : Function.Injective f) :
    Module.length O (A ⧸ LinearMap.range f) = Ring.ord O (LinearMap.det f) := by
  classical
  let e := LinearEquiv.ofInjective f hf
  let h := e.symm.finrank_eq
  let b := Free.chooseBasis O A
  let a := smithNormalFormCoeffs b h
  let u := smithNormalFormTopBasis b h
  let v := (smithNormalFormBotBasis b h).map e.symm
  have ev : f ∘ v = fun i => a i • u i := by
    funext i
    rw [Function.comp_apply, Basis.map_apply]
    change (e (e.symm _) : A) = _
    rw [LinearEquiv.apply_symm_apply]
    exact smithNormalFormBotBasis_def b h i
  have det : LinearMap.det f * u.det v = ∏ i, a i := by
    rw [← u.det_comp, ev, AlternatingMap.map_smul_univ, Basis.det_self, smul_eq_mul, mul_one]
  rw [← Ring.ord_mul_of_isUnit_right (u.isUnit_det v), det,
    ((LinearMap.range f).quotientEquivPiSpan b h).length_eq, Module.length_pi_of_fintype]
  change ∑ i, Ring.ord O (a i) = _
  generalize (Finset.univ : Finset (Free.ChooseBasisIndex O A)) = s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.prod_insert hi, ih, Ring.ord_mul']
    exact mem_nonZeroDivisors_iff_ne_zero.mpr (smithNormalFormCoeffs_ne_zero b h i)


variable [Fintype A] [DecidableEq A]

/-- Determinant method for a length lower bound. -/
theorem length_add_det (L : Ideal O) (N : Matrix A A O) (hd : N.det ≠ 0)
    {M : Type*} [AddCommGroup M] [Module O M] (F : M →ₗ[O] (A → O ⧸ L))
    (hF : ∀ j, (fun i => Ideal.Quotient.mk _ (N i j)) ∈ LinearMap.range F) :
    Fintype.card A * Module.length O (O ⧸ L) ≤
      Module.length O M + Ring.ord O N.det := by
  let W := LinearMap.range F
  rw [← length_pi, Module.length_eq_add_of_exact W.subtype W.mkQ W.subtype_injective
    W.mkQ_surjective (by rw [LinearMap.exact_iff, ker_mkQ, range_subtype])]
  refine add_le_add (Module.length_le_of_surjective _ F.surjective_rangeRestrict) ?_
  rw [← LinearMap.det_toLin', ← length_coker]
  · let π := W.mkQ ∘ₗ LinearMap.pi (fun i => L.mkQ ∘ₗ LinearMap.proj i)
    have h : Function.Surjective π :=
      W.mkQ_surjective.comp (Function.Surjective.piMap (fun _ => L.mkQ_surjective))
    have e : π ∘ₗ N.toLin' = 0 := by
      apply (Pi.basisFun O A).ext
      intro j
      rw [LinearMap.comp_apply, Matrix.toLin'_apply, Pi.basisFun_apply, Matrix.mulVec_single_one]
      exact (Quotient.mk_eq_zero W).mpr (hF j)
    refine Module.length_le_of_surjective ((LinearMap.range _).liftQ π ?_) ?_
    · rintro _ ⟨x,rfl⟩; exact DFunLike.congr_fun e x
    · intro y; obtain ⟨x,rfl⟩ := h y; exact ⟨Submodule.Quotient.mk x,rfl⟩
  · simpa [← LinearMap.det_toLin', LinearMap.det_eq_zero_iff_ker_ne_bot,
      LinearMap.ker_eq_bot] using hd

/-- Determinant criterion for quotient length. A matrix landing modulo
`p^((b+1)n)` in the range of `F`, with determinant dividing `p^(bn * #A)`,
contributes length at least `n * #A`. -/
theorem length_det_lower {p : O} (hp : p ≠ 0) (hn : ¬ IsUnit p)
    (b n : ℕ) (N : Matrix A A O) (hd : N.det ∣ p ^ (b*n*Fintype.card A))
    {M : Type*} [AddCommGroup M] [Module O M]
    (F : M →ₗ[O] (A → O ⧸ Ideal.span {p ^ ((b+1)*n)}))
    (hF : ∀ j, (fun i => Ideal.Quotient.mk _ (N i j)) ∈ LinearMap.range F) :
    n * (Fintype.card A : ℕ∞) ≤ Module.length O M := by
  have hp' := mem_nonZeroDivisors_iff_ne_zero.mpr hp
  have ho : 1 ≤ Ring.ord O p := by
    rwa [Order.one_le_iff_ne_zero, Ring.ord, Ne, Module.length_eq_zero_iff,
      Submodule.Quotient.subsingleton_iff, Ideal.span_singleton_eq_top]
  have hne : N.det ≠ 0 := ne_zero_of_dvd_ne_zero (pow_ne_zero _ hp) hd
  have h := (length_add_det _ N hne F hF).trans (add_le_add le_rfl (Ring.ord_le_ord_of_dvd hd))
  apply (ENat.add_le_add_iff_right (Ring.ord_ne_top (pow_mem hp' (b*n*Fintype.card A)))).mp
  refine le_trans ?_ h
  rw [← Ring.ord, Ring.ord_pow hp', Ring.ord_pow hp']
  push_cast [nsmul_eq_mul]
  calc
    _ ≤ n * (Fintype.card A : ℕ∞) * Ring.ord O p
        + b * n * Fintype.card A * Ring.ord O p :=
      add_le_add (le_mul_of_one_le_right zero_le ho) le_rfl
    _ = _ := by ring

variable {J T : Type*} [Fintype J] [CommRing T] [Algebra O T]
variable {p : Nat.Primes} {b n k u : ℕ}

/-- Diamond jet length lower bound. -/
theorem diamond_length (hp : (p.val : O) ≠ 0) (hn : ¬ IsUnit (p.val : O))
    (hk : (Fintype.card J + 1)*n ≤ k)
    (hu : (b+1)*k ≤ u)
    (K : Ideal T) (τ : T →ₗ[O] (A → Lambda p u J O))
    (hz : ∀ t ∈ K, ∀ i, τ t i ∈ Lambda.ideal (b+1) ^ k)
    (hr : ∀ (j : J) t, ∃ x y, ∀ i, g j ^ 2 * τ t i = g j * τ x i + τ y i)
    (t : A → T)
    (hd : (Matrix.of fun i j => Lambda.aug (τ (t j) i)).det
      ∣ (p.val : O) ^ (b*n*Fintype.card A)) :
    Fintype.card A * (n : ℕ∞)^(Fintype.card J+1) ≤
      2^Fintype.card J * Module.length O (T ⧸ K) := by
  classical
  let I : Ideal O := Ideal.span {(p.val : O) ^ (b+1)}
  let L : Ideal O := Ideal.span {(p.val : O) ^ ((b+1)*n)}
  have hL : I ^ (k - Fintype.card J * n) ≤ L := by
    unfold L
    rw [pow_mul, ← Ideal.span_singleton_pow]
    apply Ideal.pow_le_pow_right
    rw [add_mul, one_mul] at hk
    omega
  obtain ⟨N,F,hN,hF⟩ := jet_matrix hu I L (Ideal.subset_span rfl) hL K τ hz hr t
  have hd' : N.det ∣ (p.val : O) ^ (b*n*Fintype.card (A × (J → Fin n))) := by
    rw [hN, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin,
      ← mul_assoc, pow_mul]
    exact pow_dvd_pow_of_dvd hd _
  have lo := length_det_lower hp hn b n N hd' F hF
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, length_pi, Fintype.card_finset] at lo
  push_cast at lo
  rw [pow_succ', mul_left_comm]
  exact lo

end OAI.NumberTheory.Transcendence.Modularity.Volume.Growth
