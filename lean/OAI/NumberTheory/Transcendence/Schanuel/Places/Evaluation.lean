module

public import OAI.NumberTheory.Transcendence.Schanuel.Places.ProductFormula
public import OAI.NumberTheory.Transcendence.Schanuel.PolynomialGap.Sheets
public import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis
import OAI.NumberTheory.Transcendence.Fields.Automorphism
import OAI.NumberTheory.Transcendence.Shared.MvPolynomial.RootGrid
import Mathlib.Analysis.Complex.Polynomial.Basic

/-!
# Evaluation on a transcendence basis

Extend a weighted polynomial estimate to a full transcendence basis. Finite Fourier projection
first bounds a coefficient by an evaluation, then gives a bound at an algebraically independent
tuple.
-/

namespace OAI.NumberTheory.Transcendence.Schanuel.Places

open PolynomialGap Metric IntermediateField MvPolynomial

@[expose] public section
variable {ι : Type}

structure Window (a : ι → ℂ) (B : Set (ι → ℂ)) (C p : ℝ) where
  cost : 0 ≤ C
  frac : p ∈ Set.Icc 0 1
  I : Type
  b : I → ℂ
  tb : IsTranscendenceBasis ℚ b
  sub : Set.range a ⊆ Set.range b
  test (P : MvPolynomial I ℤ) (hp : P ≠ 0) :
    ∃ σ τ : Arch, (∀ i, ‖σ (b i)‖ ≤ Real.exp C) ∧ (∀ i, ‖τ (b i)‖ ≤ Real.exp C) ∧
      (σ ∘ a) ∈ B ∧
      0 ≤ p * (Place.arch σ).log (aeval b P) + (1-p) * (Place.arch τ).log (aeval b P)
end

namespace Window

variable {ι κ : Type}

-- Enlarge from coefficients to points recovering chosen independent variables.
lemma thicken (P : MvPolynomial ι ℂ) (d : ι →₀ ℕ) (b : ι → ℂ) :
    ∃ x : ι → ℂ, (∀ i, ‖x i‖ ≤ 2) ∧ ‖coeff d P‖ ≤ ‖eval x P‖ ∧
      ∀ i, b i ∈ (ℚ⟮x i⟯).acl := by
  obtain ⟨z,hz,hle⟩ := P.exists_root_norm_ge_coeff d LinearMap.id
  choose n hn using fun i => exists_nat_gt ‖b i‖
  let r i := b i / (n i : ℂ)
  let u i := Polynomial.C (z i) + Polynomial.X * Polynomial.C (r i)
  let q : Polynomial ℂ := aeval u P
  have e t : q.eval t = eval (fun i => z i + t * r i) P := by
    change ((Polynomial.aeval t).comp (aeval u)) P = _
    simp [comp_aeval, u, aeval_eq_eval, mul_comm _ t]
  obtain ⟨t, ht, hh⟩ := q.exists_root_norm_ge_coeff 0 LinearMap.id
  let x i := z i + t * r i
  have pn i : (0:ℝ) < n i := lt_of_le_of_lt (norm_nonneg _) (hn i)
  refine ⟨x, fun i => ?_, hle.trans ?_, fun i => ?_⟩
  · have hr : ‖r i‖ ≤ 1 := by
      simpa [r] using (div_le_one (pn i)).mpr (hn i).le
    exact (norm_add_le ..).trans <| by
      rw [(hz i).norm_eq_one, norm_mul, ht.norm_eq_one, one_mul, ← one_add_one_eq_two]
      exact add_le_add le_rfl hr
  · simpa [Polynomial.coeff_zero_eq_eval_zero, e] using hh
  · let K := (ℚ⟮x i⟯).acl
    have m {w : ℂ} (h : IsOfFinOrder w) : w ∈ K := mem_acl.mpr
      (IsAlgebraic.of_pow h.orderOf_pos (by rw [pow_orderOf_eq_one]; exact isAlgebraic_one))
    have hx : x i ∈ K := le_acl (ℚ⟮x i⟯) (mem_adjoin_simple_self ℚ _)
    have ht0 : t ≠ 0 := norm_pos_iff.mp (by rw [ht.norm_eq_one]; norm_num)
    have en : (n i : ℂ) ≠ 0 := by exact_mod_cast (pn i).ne'
    have eb : (x i - z i) / t * (n i : ℂ) = b i := by
      simp [x, r, ht0, en]
    rw [← eb]
    exact K.mul_mem (K.div_mem (K.sub_mem hx (m (hz i))) (m ht)) (K.natCast_mem _)

lemma point_conjugacy {b : ι → ℂ} (h : IsTranscendenceBasis ℚ b)
    (σ : Arch) (x : ι → ℂ) (hx : ∀ i, σ (b i) ∈ (ℚ⟮x i⟯).acl) :
    ∃ τ : Arch, ∀ i, τ (b i) = x i := by
  have hσ : IsTranscendenceBasis ℚ (σ ∘ b) := by
    apply IsTranscendenceBasis.of_comp σ.symm.toAlgHom σ.symm.injective
    simpa [Function.comp_def]
  refine Fields.exists_equiv_tb h (tb_iff.mpr ⟨hσ.1.replace_singletons (fun i =>
    mem_acl.mp (hx i)), top_unique ?_⟩)
  rw [← (tb_iff.mp hσ).2, acl_le_acl, adjoin_le_iff]
  rintro _ ⟨i,rfl⟩
  exact acl_mono (adjoin.mono ℚ _ (Set.range x)
    (Set.singleton_subset_iff.mpr (Set.mem_range_self i))) (hx i)

lemma sum_eval {b : κ → ℂ} {a : ι → ℂ} (P : MvPolynomial (κ ⊕ ι) ℤ)
    (x : κ → ℂ) (s : ι → ℂ) (τ : Arch)
    (hτ : ∀ i, τ (Sum.elim b a i) = Sum.elim x s i) :
    eval x (MvPolynomial.map (aeval s).toRingHom (sumRingEquiv ℤ κ ι P)) =
      τ (aeval (Sum.elim b a) P) := by
  induction P using MvPolynomial.induction_on with
  | C c => simp
  | add p q ih jh => rw [map_add, map_add, map_add, ih, jh, map_add, map_add]
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, map_mul, map_mul]
    rw [aeval_X, hτ]
    cases i <;> simp

lemma extend_test [Finite ι] {a : ι → ℂ} (ha : AlgebraicIndependent ℚ a)
    {b : κ → ℂ} (hb : IsTranscendenceBasis ℚ (Sum.elim b a))
    (P : MvPolynomial (κ ⊕ ι) ℤ) (hp : P ≠ 0) {R : ℝ} (hR : 2 ≤ R) :
    ∃ Q : MvPolynomial ι ℤ, Q ≠ 0 ∧
      ∀ s : ι → ℂ, AlgebraicIndependent ℚ s → (∀ i, ‖s i‖ ≤ R) →
        ∃ τ : Arch, τ ∘ a = s ∧ (∀ i, ‖τ (Sum.elim b a i)‖ ≤ R) ∧
          Real.log ‖aeval s Q‖ ≤ (Place.arch τ).log (aeval (Sum.elim b a) P) := by
  let P' := sumRingEquiv ℤ κ ι P
  have hP' : P' ≠ 0 := by simpa [P']
  obtain ⟨d,hd⟩ := (support_nonempty.mpr hP')
  have hn := mem_support_iff.mp hd
  refine ⟨_,hn,fun s hs hR' => ?_⟩
  obtain ⟨σ,hσ⟩ := Fields.exists_auto_ai ha hs
  obtain ⟨x,hx,hle,hb'⟩ := thicken (MvPolynomial.map (aeval s).toRingHom P') d (σ ∘ b)
  obtain ⟨τ,hτ⟩ := point_conjugacy hb σ (Sum.elim x s) (fun
    | .inl i => hb' i
    | .inr i => by
      simpa [hσ] using le_acl _ (mem_adjoin_simple_self ℚ (s i)))
  refine ⟨τ, funext fun i => hτ (.inr i), fun i => ?_, ?_⟩
  · rw [hτ]
    cases i with
    | inl i => exact (hx i).trans hR
    | inr i => exact hR' i
  have hs' : AlgebraicIndependent ℤ s := hs.restrictScalars (Int.cast_injective (α := ℚ))
  refine Real.log_le_log (norm_pos_iff.mpr ((map_ne_zero_iff _ hs').mpr hn)) ?_
  exact ((congrArg norm (coeff_map (aeval s).toRingHom P' d)).symm.le.trans hle).trans
    (congrArg norm (sum_eval P x s τ hτ)).le

public theorem of_family {t : Type} [Fintype t] {x : t → ℂ} {m : ℕ} {idx : Fin m → t}
    (S : Family x idx) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      Nonempty (Window (x ∘ idx) (ball (x ∘ idx) (S.r n)) C ((S.k n : ℝ)^(-(1-S.ξ)))) := by
  obtain ⟨T,hT⟩ := exists_tb_sum S.indep
  have hb : IsTranscendenceBasis ℚ (Sum.elim ((↑) : T → ℂ) (x ∘ idx)) := by
    refine (isTranscendenceBasis_equiv' (Equiv.sumComm ..) ?_).mpr hT
    funext i
    cases i <;> rfl
  let C := max (‖x‖+1) S.R
  have hnear : ‖x‖ + 1 ≤ C := le_max_left ..
  have hfar : S.R ≤ C := le_max_right ..
  have hC : 0 ≤ C := (zero_le_one.trans S.hR).trans hfar
  have hCe := Real.add_one_le_exp C
  have ce : C ≤ Real.exp C := (le_add_of_nonneg_right zero_le_one).trans hCe
  refine ⟨C, hC, fun n => ?_⟩
  let p := (S.k n : ℝ)^(-(1-S.ξ))
  have hp : p ∈ Set.Icc (0:ℝ) 1 :=
    ⟨Real.rpow_nonneg (Nat.cast_nonneg _) _, Real.rpow_le_one_of_one_le_of_nonpos
      (by exact_mod_cast (S.k_large n).trans' (by decide : 1 ≤ 2))
      (neg_nonpos.mpr (sub_nonneg.mpr S.hξ.2.le))⟩
  refine ⟨⟨hC, hp, _, _, hb,
    Set.range_subset_iff.mpr (fun i => ⟨.inr i,rfl⟩), fun P hP => ?_⟩⟩
  obtain ⟨Q,hQ,h⟩ := extend_test S.indep hb P hP
    (show 2 ≤ Real.exp C by linarith only [hCe,hfar,S.hR])
  obtain ⟨s,hs,asi,u,hu,aui,hQ'⟩ := (S.sheet n).test Q hQ
  have sb : ‖S.w n s‖ ≤ Real.exp C := by
    have le : dist (S.w n s) x ≤ 1 := ((S.sheet n).close s hs).trans
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr (Real.rpow_nonneg (Nat.cast_nonneg _) _)))
    linarith only [le, norm_sub_norm_le (S.w n s) x, dist_eq_norm_sub (S.w n s) x,
      hnear,ce]
  obtain ⟨σ,eσ,hσ,lσ⟩ := h s asi (fun i => by
    rw [← (S.sheet n).base s hs]
    exact (norm_le_pi_norm _ (idx i)).trans sb)
  obtain ⟨τ,_,hτ,lτ⟩ := h u aui (fun i =>
    (norm_le_pi_norm _ _).trans ((mem_ball_zero_iff.mp hu).le.trans (hfar.trans ce)))
  exact ⟨σ,τ,hσ,hτ,eσ.symm ▸ hs,
    ((Nat.cast_nonneg _).trans hQ').trans (add_le_add
      (mul_le_mul_of_nonneg_left lσ hp.1)
      (mul_le_mul_of_nonneg_left lτ (sub_nonneg.mpr hp.2)))⟩

end Window
end OAI.NumberTheory.Transcendence.Schanuel.Places
