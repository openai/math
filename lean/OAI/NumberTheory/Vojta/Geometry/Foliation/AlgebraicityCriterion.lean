module

public import OAI.NumberTheory.Vojta.Geometry.Foliation.Wronskian
public import OAI.NumberTheory.Vojta.Geometry.Foliation.UnitBall
import OAI.NumberTheory.Transcendence.Shared.FieldDerivation
import OAI.NumberTheory.Transcendence.Fields.Disjoint

/-!
# A slope criterion for algebraicity
-/

open Module Function MeasureTheory
open OAI.NumberTheory.Transcendence
namespace OAI.NumberTheory.Vojta.Geometry.Foliation

variable {k K : Type} [Field k] [Field K] [Algebra k K]
variable (P : Submodule K (Derivation k K K))


@[expose] public def HasFirst : Prop :=
  ∃ (I : Type) (_ : Fintype I) (x : I → K), AlgebraicIndependent k x ∧
    ∀ D : Derivation k K K, D ∈ P ↔ ∀ i, D (x i) = 0

private lemma select {E : Type} [AddCommGroup E] [Module K E]
    [FiniteDimensional K E] {X : Type} (l : X → Dual K E) :
    ∃ (I : Type) (_ : Fintype I) (x : I → X),
      (∀ u : I → K, ∃ e, ∀ i, l (x i) e = u i) ∧
      (∀ e : E, (∀ i, l (x i) e = 0) → ∀ z, l z e = 0) := by
  obtain ⟨s, hsub, hspan, hind⟩ := exists_linearIndependent K (Set.range l)
  let := hind.finite
  choose x hx using fun i : s ↦ hsub i.2
  refine ⟨s, Fintype.ofFinite _, x, ?_, ?_⟩
  · intro u
    obtain ⟨f, hf⟩ := Fields.exists_linearMap hind u
    obtain ⟨e, rfl⟩ := (evalEquiv K E).surjective f
    exact ⟨e, fun i ↦ by rw [hx]; exact hf i⟩
  · intro e he z
    have le : Submodule.span K (Set.range l) ≤ LinearMap.ker (evalEquiv K E e) := by
      rw [← hspan, Submodule.span_le]
      intro f hf
      change f e = 0
      simpa only [hx] using he ⟨f, hf⟩
    exact le (Submodule.subset_span ⟨z, rfl⟩)


private lemma of_not_first [CharZero K] [FiniteDimensional K (Derivation k K K)]
    (h : ¬ HasFirst P) :
    ∃ (I : Type) (_ : Fintype I) (x : I → K),
      AlgebraicIndependent (constants P) x ∧ finrank K P < Fintype.card I := by
  let l (z : K) : Dual K (Derivation k K K) :=
    { toFun := fun D ↦ D z
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  obtain ⟨J, _, y, hy, hy'⟩ := select fun z : constants P ↦ l z
  let Q := LinearMap.ker (LinearMap.pi fun j ↦ l (y j))
  have mem (D : Derivation k K K) : D ∈ Q ↔ ∀ j, D (y j) = 0 :=
    LinearMap.mem_ker.trans funext_iff
  have hp : P < Q := by
    refine lt_of_le_of_ne (fun D hD ↦ (mem D).mpr fun j ↦ (y j).2 ⟨D, hD⟩) (fun eq ↦ h ?_)
    refine ⟨J, inferInstance, fun j ↦ y j, ?_, ?_⟩
    · exact FieldDerivation.algebraicIndependent_iff_deriv.mpr hy
    · exact fun D ↦ (iff_of_eq (congrArg (D ∈ ·) eq)).trans (mem D)
  obtain ⟨I, _, x, hx, hx'⟩ := select fun z ↦ (l z).comp Q.subtype
  refine ⟨I, inferInstance, x, FieldDerivation.algebraicIndependent_iff_deriv.mpr ?_,
    lt_of_lt_of_le (Submodule.finrank_lt_finrank_of_lt hp) ?_⟩

  · intro u
    obtain ⟨⟨D, hD⟩, he⟩ := hx u
    have halt (z : constants P) : D z = 0 := hy' D ((mem D).mp hD) z
    exact ⟨{
      toFun := D
      map_add' := map_add D
      map_smul' := by
        intro z a
        change D (z * a) = z * D a
        rw [D.leibniz, halt z, smul_zero, add_zero, smul_eq_mul]
      map_one_eq_zero' := D.map_one_eq_zero
      leibniz' := D.leibniz
    }, he⟩
  · rw [← finrank_pi K]
    apply LinearMap.finrank_le_finrank_of_injective
      (f := LinearMap.pi fun i ↦ (l (x i)).comp Q.subtype)
    rw [injective_iff_map_eq_zero]
    exact fun D he ↦ Subtype.ext (Derivation.ext (hx' D (congrFun he)))


private lemma independent_pow {I : Type} [Fintype I] {x : I → K}
    (hx : AlgebraicIndependent k x) (d : ℕ) :
    LinearIndependent k (fun e : I → Fin d ↦ ∏ i, x i ^ (e i).val) := by
  let f (e : I → Fin d) := Finsupp.equivFunOnFinite.symm (fun i ↦ (e i).val)
  have hf : Injective f :=
    fun _ _ h ↦ funext fun i ↦ Fin.ext (congrFun (Finsupp.equivFunOnFinite.symm.injective h) i)
  have := (IntermediateField.ai_iff_li_monomials.mp hx).comp f hf
  convert! this using 1
  ext e
  simp [f, Finsupp.prod_fintype]


private lemma det_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (A : Matrix ι ι K) (hA : ∀ i j, v (A i j) ≤ 1) :
    v A.det ≤ 1 := by
  rw [Matrix.det_apply']
  refine (hv.apply_sum_le_sup Finset.univ_nonempty).trans (Finset.sup'_le _ _ ?_)
  intro σ _
  rw [map_mul, map_prod]
  exact (mul_le_of_le_one_left (Finset.prod_nonneg fun _ _ ↦ v.nonneg _)
    (hv.apply_intCast_le_one (map_zero_le v 1) (map_one v) (map_neg_eq_map v))).trans
    (Finset.prod_le_one₀ (fun _ _ ↦ v.nonneg _) (fun _ _ ↦ hA _ _))

private lemma wr_le {ι : Type} [Fintype ι] [DecidableEq ι] {v : AbsoluteValue K ℝ}
    (hv : IsNonarchimedean v) (f : ι → K) (hf : ∀ i, v (f i) ≤ 1)
    (w : ι → List P)
    (hw : ∀ i, ∀ d ∈ w i, ∀ z, v z ≤ 1 → v (d.val z) ≤ 1) :
    v (wr P f w) ≤ 1 := by
  refine det_le hv _ (fun i j ↦ ?_)
  change v (row P f (w i) j) ≤ 1
  specialize hw i
  generalize w i = l at *
  induction l with
  | nil => exact hf j
  | cons d l ih =>
    exact hw d (List.mem_cons_self ..) _ (ih (fun d hd ↦ hw d (List.mem_cons_of_mem _ hd)))


private lemma clear {I : Type} [Fintype I] (x : I → K) (d : ℕ) (v : AbsoluteValue K ℝ) :
    ∃ b : K, 0 < v b ∧ v b ≤ Real.exp (d * ∑ i, |Real.log (v (x i))|) ∧
      ∀ e : I → Fin d, v (∏ i, x i ^ (e i).val) ≤ v b := by
  let y (i) := if 1 ≤ v (x i) then x i else 1
  have hy (i) : v (y i) = max (v (x i)) 1 := by
    by_cases h : 1 ≤ v (x i)
    · simp [y, h]
    · simp [y, h, le_of_not_ge h]
  refine ⟨∏ i, y i ^ d, ?_, ?_, ?_⟩
  · simp only [map_prod, map_pow, hy]
    exact Finset.prod_pos fun _ _ ↦ pow_pos (lt_of_lt_of_le zero_lt_one (le_max_right _ _)) _
  · simp only [map_prod, map_pow, hy, Finset.mul_sum, Real.exp_sum, Real.exp_nat_mul]
    apply Finset.prod_le_prod₀
    · exact fun _ _ ↦ pow_nonneg (le_trans zero_le_one (le_max_right _ _)) _
    intro i _
    apply pow_le_pow_left₀ (le_trans zero_le_one (le_max_right _ _))
    refine max_le ?_ (Real.one_le_exp (abs_nonneg _))
    rcases (v.nonneg (x i)).eq_or_lt with h|h
    · exact h ▸ Real.exp_nonneg _
    exact (Real.exp_log h).symm.trans_le (Real.exp_le_exp.mpr (le_abs_self _))

  · intro e
    simp only [map_prod, map_pow, hy]
    exact Finset.prod_le_prod₀ (fun _ _ ↦ pow_nonneg (v.nonneg _) _)
      fun i _ ↦ (pow_le_pow_left₀ (v.nonneg _) (le_max_left _ 1) _).trans
        (pow_le_pow_right₀ (le_max_right _ _) (e i).isLt.le)


variable {V : Type} [MeasurableSpace V] {G : GloballyValuedField K V}
  [CharZero K] [FiniteDimensional K (Derivation k K K)]

/-- Wronskian criterion for algebraicity. -/
public lemma first (hP : Involutive P) (p : AdelicMetric G P)
    (hp : ∀ᵐ v ∂G.μ, ∀ d : P, p v d ≤ 1 → ∀ z, G.abs v z ≤ 1 → G.abs v (d.val z) ≤ 1)
    (r : ℝ) (hr : 0 < r)
    (hs : ∀ (I : Type) [Fintype I] (t : MultilinearMap K (fun _ : I ↦ ↥P) K), (∃ a, t a ≠ 0) →
      ∀ c : V → ℝ, Integrable c G.μ →
      (∀ᵐ v ∂G.μ, ∀ a, (∀ i, p v (a i) ≤ 1) → G.abs v (t a) ≤ Real.exp (c v)) →
        (Fintype.card I : ℝ) * r ≤ ∫ v, c v ∂G.μ) :
    HasFirst P := by
  classical
  by_contra bad
  obtain ⟨I, _, x, hx, hnum⟩ := of_not_first P bad
  let c v := ∑ i, |Real.log (G.abs v (x i))|
  have hc : Integrable c G.μ := integrable_finsetSum _ fun i _ ↦ (G.integrable (x i)).abs
  let C := ∫ v, c v ∂G.μ

  obtain ⟨b, hb⟩ := exists_nat_gt (2 * C / r)
  obtain ⟨d, hd⟩ := exists_gt (2 * b ^ finrank K P)
  have hd0 : 0 < d := Nat.zero_le _ |>.trans_lt hd
  let N := Fintype.card (I → Fin d)
  have lo : 2 * (b*d) ^ finrank K P < N := by
    simp only [N, Fintype.card_fun, Fintype.card_fin, mul_pow, ← mul_assoc]
    refine (Nat.mul_lt_mul_of_pos_right hd (pow_pos hd0 _)).trans_le ?_
    rw [← pow_succ']
    exact Nat.pow_le_pow_right hd0 hnum
  let f (e : I → Fin d) := ∏ i, x i ^ (e i).val
  obtain ⟨n, t, hn, hcount, he⟩ := exists_tensor P f hP (independent_pow hx d)
  let L := Fintype.card (Σ i, Fin (n i))
  have count : N * (b*d) ≤ 2 * L := by
    have h1 : N * (b*d) ≤ L + (b*d) ^ finrank K P * (b*d) := hcount _
    have h2 := Nat.mul_le_mul_right (b*d) lo.le
    rw [Nat.mul_assoc 2] at h2
    omega
  have cost : L * r ≤ ∫ v, (N : ℝ)*(d*c v) ∂G.μ := by
    apply hs _ t hn _ ((hc.const_mul _).const_mul _)
    filter_upwards [hp] with v hv a ha
    let w := G.abs v
    obtain ⟨q, hq, hqexp, hqf⟩ := clear x d w

    rw [Real.exp_nat_mul]
    suffices w (q⁻¹ ^ N * t a) ≤ 1 by
      rw [map_mul, map_pow, map_inv₀, inv_pow, inv_mul_le_iff₀ (pow_pos hq _), mul_one] at this
      exact this.trans (pow_le_pow_left₀ hq.le hqexp _)
    rw [he]
    refine wr_le P (G.nonarch v) _ ?_ _ ?_
    · intro e
      change w (q⁻¹ * f e) ≤ 1
      rw [map_mul, map_inv₀, inv_mul_le_iff₀ hq, mul_one]
      exact hqf e
    · intro i d hd
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hd
      exact hv _ (ha _)
  rw [integral_const_mul, integral_const_mul] at cost
  rw [div_lt_iff₀ hr] at hb
  have : (2 : ℝ) * (N * (d * C)) < 2 * (N * (d * C)) := calc
    _ = (N * d : ℝ) * (2 * C) := by ring
    _ < (N * d : ℝ) * (b * r) := by
      have hN : 0 < N := Nat.zero_le _ |>.trans_lt lo
      exact mul_lt_mul_of_pos_left hb (by positivity)
    _ = (N * (b*d) : ℝ) * r := by ring
    _ ≤ (2 * L : ℝ) * r := mul_le_mul_of_nonneg_right (by exact_mod_cast count) hr.le
    _ ≤ _ := by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left cost (by norm_num)
  exact lt_irrefl _ this

end OAI.NumberTheory.Vojta.Geometry.Foliation
