module

public import OAI.NumberTheory.Langlands.LocalWD.Away.Realizes
public import OAI.NumberTheory.Langlands.CommonPower
import OAI.NumberTheory.Langlands.FRep.Continuous

/-!
# The locus of semisimple elements of the decomposition group
-/

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Locus

open LieTheory.Langlands

open Module Module.End LocalWD.Away WeilDegree

variable {k : Type} [Field k]
    {V : Type} [AddCommGroup V] [Module k V] {G W : Type}

section Continuity

variable [TopologicalSpace k] [IsTopologicalRing k] [TopologicalSpace G]

private theorem dense_mem [T2Space k] [TopologicalSpace V] [IsModuleTopology k V]
    {i : W → G} (hi : DenseRange i) {f : G → V} (hf : Continuous f)
    (S : Submodule k V) (h : ∀ w, f (i w) ∈ S) (g : G) : f g ∈ S := by
  suffices f g ∈ S.dualAnnihilator.dualCoannihilator by simpa
  rw [Submodule.mem_dualCoannihilator]
  intro φ hφ
  rw [Submodule.mem_dualAnnihilator] at hφ
  exact hi.induction_on g
    (isClosed_eq ((IsModuleTopology.continuous_of_linearMap φ).comp hf) continuous_const)
    (fun w => hφ _ (h w))

variable [FiniteDimensional k V] [TopologicalSpace (End k V)] [IsModuleTopology k (End k V)]

private theorem cont_exp [CharZero k] {N : End k V} (hN : IsNilpotent N) :
    Continuous (fun a : k => endExp (a • N)) := by
  have := IsModuleTopology.isTopologicalRing k (End k V)
  let := Module.compHom V (algebraMap ℚ k)
  obtain ⟨m, hm⟩ := hN
  have h (a : k) : (a • N)^m = 0 := by rw [smul_pow, hm, smul_zero]
  simp_rw [endExp_eq, IsNilpotent.exp_eq_sum (h _), smul_pow, smul_comm (_ : ℚ)]
  fun_prop

private theorem cont_conj [Group G] {X : FRep k G} (hX : X.IsContinuous)
    (e : X ≃ₗ[k] V) : Continuous (fun g => e.conjAlgEquiv k (X.ρ g)) := by
  have := IsModuleTopology.isTopologicalRing k (End k V)
  let n := Fin (finrank k X)
  let b := Module.finBasis k X
  let M : End k X ≃ₗ[k] Matrix n n k := LinearMap.toMatrix b b
  have : IsModuleTopology k (Matrix n n k) := by
    change IsModuleTopology k (n → n → k)
    infer_instance
  have := (IsModuleTopology.continuous_of_linearMap
    ((e.conjAlgEquiv k).toLinearMap ∘ₗ M.symm.toLinearMap)).comp (hX.matrix b)
  change Continuous (fun g => e.conjAlgEquiv k (M.symm (M (X.ρ g)))) at this
  simpa using this

end Continuity

variable [CharZero k]

private theorem extend_ss [FiniteDimensional k V] [TopologicalSpace k]
    [IsTopologicalRing k] [T2Space k] [TopologicalSpace G]
    [TopologicalSpace (End k V)] [IsModuleTopology k (End k V)]
    {i : W → G} (hi : DenseRange i) {R : G → End k V} (hR : Continuous R)
    {A : (End k V)ˣ} (hA : IsSemisimple A.val)
    {n : ℕ} (hn : 0 < n) (h : ∀ w, ∃ m : ℤ, R (i w) ^ n = ((A ^ m)^n).val)
    (g : G) (hg : IsUnit (R g)) : IsSemisimple (R g) := by
  have := IsModuleTopology.isTopologicalRing k (End k V)
  rw [← Jordan.semisimple_pow_iff hg hn]
  have hB : IsSemisimple (A⁻¹).val := by
    simpa using (Jordan.semisimple_zpow_iff A (by decide : (-1 : ℤ) ≠ 0)).mpr hA
  have hc : Commute A.val (A⁻¹).val := by simp [Commute, SemiconjBy]
  apply IsSemisimple.of_mem_adjoin_pair hc hA hB
  let S := Algebra.adjoin k {A.val, (A⁻¹).val}
  refine dense_mem hi (hR.pow n) S.toSubmodule ?_ g
  intro w
  change R (i w)^n ∈ S
  obtain ⟨m, hm⟩ := h w
  rw [hm, Units.val_pow_eq_pow_val]
  refine pow_mem ?_ _
  cases m with
  | ofNat a =>
    change (A ^ a).val ∈ S
    rw [Units.val_pow_eq_pow_val]
    exact pow_mem (Algebra.subset_adjoin (.inl rfl)) _
  | negSucc a =>
    rw [zpow_negSucc, ← inv_pow, Units.val_pow_eq_pow_val]
    exact pow_mem (Algebra.subset_adjoin (.inr rfl)) _

section Algebra

variable [FiniteDimensional k V] {R N : End k V} (hN : IsNilpotent N)
    {χ : k} (h : ∀ x, R (N x) = χ • N (R x))

include hN h

private theorem ss_nontrivial (hχ : χ ≠ 1) (t : k) :
    IsSemisimple (endExp (t • N) * R) ↔ IsSemisimple R := by
  let b := t / (1 - χ)
  have hb : b = t + b * χ := by
    have := div_mul_cancel₀ t (sub_ne_zero.mpr (Ne.symm hχ))
    change b * (1 - χ) = t at this
    rw [← this]
    ring
  let e := expEquiv hN b
  have he (x : V) : e (R x) = (endExp (t • N) * R) (e x) := by
    change endExp (b • N) _ = endExp _ (R (endExp (b • N) x))
    rw [commute_exp_smul hN hN R _ h, exp_smul_add hN, ← hb]
  exact ⟨Jordan.semisimple_of_injective e.toLinearMap he e.injective,
    Jordan.semisimple_of_surjective e.toLinearMap he e.surjective⟩

private theorem locus_alg (hRu : IsUnit R) (hR : IsSemisimple R) (t : k) :
    IsSemisimple (endExp (t • N) * R) ↔ χ ≠ 1 ∨ t • N = 0 := by
  by_cases hc : χ ≠ 1
  · rw [ss_nontrivial hN h hc]
    exact iff_of_true hR (.inl hc)
  rw [or_iff_right hc]
  rw [not_ne_iff] at hc
  subst χ
  let := Module.compHom V (algebraMap ℚ k)
  have he : Commute (endExp (t • N)) R := by
    unfold Commute SemiconjBy
    ext x
    rw [mul_apply, mul_apply, commute_exp_smul hN hN R _ h, mul_one]
  have hun : Jordan.ss (endExp (t • N)) = 1 :=
    Jordan.ss_eq_one.mpr (by rw [endExp_eq]; exact (hN.smul t).isNilpotent_exp_sub_one)
  rw [← Jordan.ss_eq_self, Jordan.ss_mul he, hun, Jordan.ss_eq_self.mpr hR,
    hRu.mul_left_inj, eq_comm, endExp_eq, (hN.smul t).exp_eq_one_iff]

end Algebra

variable [TopologicalSpace k] [IsTopologicalRing k] [T2Space k]
    [TopologicalSpace G] [Group W] [TopologicalSpace W] [WeilDegree W]

private theorem ss_ext {D : WD k W}
    [TopologicalSpace (End k D)] [IsModuleTopology k (End k D)]
    {i : W → G} (hi : DenseRange i) {χ : G → k} (hχ : Continuous χ)
    (hnorm : ∀ w, χ (i w) = normChar W k w)
    {R : G → End k D} (hR : Continuous R)
    (hri : ∀ w, R (i w) = D.r.ρ w) (hu : ∀ g, IsUnit (R g)) (c : G → k)
    (hss : let g := i (frob W); IsSemisimple (endExp (c g • D.N) * R g))
    (g : G) :
    IsSemisimple (endExp (c g • D.N) * R g) ↔ χ g ≠ 1 ∨ c g • D.N = 0 := by
  have := IsModuleTopology.isTopologicalRing k (End k D)
  have rel (g : G) (x : D) : R g (D.N x) = χ g • D.N (R g x) := by
    have e : R g * D.N = χ g • (D.N * R g) := by
      rw [← sub_eq_zero, ← Submodule.mem_bot (R := k)]
      refine dense_mem hi ((hR.mul continuous_const).sub (hχ.smul (continuous_const.mul hR)))
        _ ?_ g
      intro w
      change R (i w) * D.N - χ (i w) • (D.N * R (i w)) ∈ (⊥ : Submodule k _)
      rw [hri, hnorm, Submodule.mem_bot, sub_eq_zero]
      ext
      exact D.relation w _
    exact DFunLike.congr_fun e x
  refine locus_alg D.nilpotent (rel g) (hu g) ?_ _
  have hχ1 : χ (i (frob W)) ≠ 1 := by
    rw [hnorm, normChar_apply, deg_frob, zpow_one]
    exact_mod_cast (show 1 < q W from one_lt_q).ne'
  dsimp only at hss
  rw [ss_nontrivial D.nilpotent (rel _) hχ1, hri] at hss
  obtain ⟨n, hn, hn'⟩ := D.openKer.exists_frob_power
  refine extend_ss hi hR (A := D.r.ρu (frob W)) hss hn (fun w => ⟨deg w, ?_⟩) g (hu g)
  rw [hri, ← hn', Units.val_pow_eq_pow_val, FRep.val_ρu]

/-- Full locus in the ambient group from semisimplicity at a single Frobenius
and a realization of the WD pair on the dense Weil subgroup. -/
public theorem locus [Group G] {i : W →* G} (hi : DenseRange i)
    {X : FRep k G} (hX : X.IsContinuous) (hss : IsSemisimple (X.ρ (i (frob W))))
    {χ : G → k} (hχ : Continuous χ) (hnorm : ∀ w, χ (i w) = normChar W k w)
    {c : G → k} (hc : Continuous c)
    {D : WD k W} (hD : Realizes (fun w => c (i w)) (X.comp i) D)
    (g : G) :
    IsSemisimple (X.ρ g) ↔ χ g ≠ 1 ∨ c g • D.N = 0 := by
  obtain ⟨e, he⟩ := hD
  change D ≃ₗ[k] X at e
  let S (g : G) := e.symm.conjAlgEquiv k (X.ρ g)
  let := moduleTopology k (End k D)
  have := IsModuleTopology.isTopologicalRing k (End k D)
  let R (g : G) := endExp (-c g • D.N) * S g
  have hR : Continuous R :=
    ((cont_exp D.nilpotent).comp hc.neg).mul (cont_conj hX e.symm)
  have hri (w : W) : R (i w) = D.r.ρ w := by
    ext x
    have hs : S (i w) x = endExp (c (i w) • D.N) (D.r.ρ w x) :=
      e.symm_apply_eq.mpr (he w x)
    change endExp _ (S _ _) = _
    rw [hs, exp_smul_add D.nilpotent, neg_add_cancel, zero_smul, endExp_zero, one_apply]
  have hu (g : G) : IsUnit (R g) := by
    apply IsUnit.mul
    · let := Module.compHom D (algebraMap ℚ k)
      rw [endExp_eq]
      exact (D.nilpotent.smul _).isUnit_exp
    · exact (X.ρu g).isUnit.map _
  have iff (g : G) : IsSemisimple (X.ρ g) ↔ IsSemisimple (endExp (c g • D.N) * R g) := by
    unfold R
    rw [← mul_assoc, ← endExp_add_smul D.nilpotent, add_neg_cancel, zero_smul,
      endExp_zero, one_mul, ← Jordan.ss_eq_self, ← Jordan.ss_eq_self]
    let f := e.symm.conjAlgEquiv k
    rw [show Jordan.ss (S g) = f (Jordan.ss (X.ρ g)) from
      Jordan.ss_algHom f.toAlgHom _]
    exact f.injective.eq_iff.symm
  exact (iff g).trans (ss_ext hi hχ hnorm hR hri hu c ((iff _).mp hss) g)

end OAI.NumberTheory.Langlands.WeightMonodromy.Locus
