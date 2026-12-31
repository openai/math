module

public import OAI.NumberTheory.Langlands.WeightMonodromy.PeriodBounds
public import OAI.NumberTheory.Langlands.WeightMonodromy.GoodPrimeTheorem
import OAI.NumberTheory.Langlands.GoodPrimeTrace

/-!
# Polynomial ranks

Paper 7 prop:ranks.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false

namespace OAI.NumberTheory.Langlands.WeightMonodromy.Ranks

open Polynomial Module LinearMap Jordan

section Algebra

variable {K k V W : Type} [Field K] [Field k]
  [AddCommGroup V] [AddCommGroup W] [Module k V] [Module k W]
  [FiniteDimensional k V] [FiniteDimensional k W]

def kernel (f : End k V) (i : K →+* k) (P : K[X]) : ℕ :=
  finrank k (ker (aeval f (P.map i)))

lemma kernel_mul (f : End k V) (i : K →+* k) {P Q : K[X]} (h : IsCoprime P Q) :
    kernel f i (P*Q) = kernel f i P + kernel f i Q := by
  have c : IsCoprime (P.map i) (Q.map i) := h.map (mapRingHom i)
  unfold kernel
  rw [Polynomial.map_mul, ←sup_ker_aeval_eq_ker_aeval_mul_of_coprime f c,
    ←Submodule.finrank_sup_add_finrank_inf_eq,
    (disjoint_ker_aeval_of_isCoprime f c).eq_bot]
  simp

omit [FiniteDimensional k V] in
lemma kernel_block (f : End k V) (i : K →+* k) (x : K) (n : ℕ) :
    kernel f i ((X-C x)^n) = nullity f (i x) n := by
  rw [kernel, nullity, Polynomial.map_pow, Polynomial.map_sub, map_X, map_C,
    _root_.map_pow, _root_.map_sub, aeval_X, aeval_C, Algebra.algebraMap_eq_smul_one,
    End.genEigenspace_nat]

omit [FiniteDimensional k V] in
lemma kernel_C (f : End k V) (i : K →+* k) {x : K} (hx : x ≠ 0) :
    kernel f i (C x) = 0 := by
  have h : ker (i x • (1 : End k V)) = ⊥ := by ext v; simp [hx]
  rw [kernel, map_C, aeval_C, Algebra.algebraMap_eq_smul_one, h]
  simp

lemma kernel_eq [IsAlgClosed K] {f : End k V} {g : End k W} {i j : K →+* k}
    (hd : finrank k V = finrank k W)
    (hn : ∀ x n, nullity f (i x) n = nullity g (j x) n) (P : K[X]) :
    kernel f i P = kernel g j P := by
  induction P using (measure natDegree).wf.induction with
  | h P ih =>
    by_cases h : P = 0
    · rw [h, kernel, kernel, Polynomial.map_zero, Polynomial.map_zero,
        _root_.map_zero, _root_.map_zero, ker_zero, ker_zero]
      simp [hd]
    by_cases e : P.degree = 0
    · have hc := eq_C_of_degree_le_zero e.le
      have ne : P.coeff 0 ≠ 0 := fun hz ↦ h (hc.trans (by rw [hz, C_0]))
      rw [hc, kernel_C f i ne, kernel_C g j ne]
    obtain ⟨x,hx⟩ := IsAlgClosed.exists_root P e
    obtain ⟨Q,hq,hxq⟩ := exists_eq_pow_rootMultiplicity_mul_and_not_dvd P h x
    have c : IsCoprime ((X-C x)^rootMultiplicity x P) Q :=
      ((irreducible_X_sub_C x).coprime_iff_not_dvd.mpr hxq).pow_left
    rw [hq, kernel_mul _ _ c, kernel_mul _ _ c, kernel_block, kernel_block, hn, ih Q]
    have pos := (rootMultiplicity_pos h).mpr hx
    rw [hq] at h
    change Q.natDegree < P.natDegree
    rw [hq, natDegree_mul (left_ne_zero_of_mul h) (right_ne_zero_of_mul h),
      natDegree_pow, natDegree_X_sub_C, mul_one]
    omega

/-- Polynomial ranks and nullities agree. -/
structure Match (f : End k V) (i : K →+* k) (g : End k W) (j : K →+* k) : Prop where
  dim : finrank k V = finrank k W
  kernel_eq (P : K[X]) : kernel f i P = kernel g j P

theorem Match.ranks {f : End k V} {g : End k W} {i j : K →+* k}
    (h : Match f i g j) (P : K[X]) :
    finrank k (range (aeval f (P.map i))) = finrank k (range (aeval g (P.map j))) := by
  have h' := h.kernel_eq P
  unfold kernel at h'
  apply Nat.add_right_cancel (m := finrank k (ker (aeval f (P.map i))))
  rw [finrank_range_add_finrank_ker, h.dim, h', finrank_range_add_finrank_ker]

lemma kernel_prod (f : End k V) (g : End k W) (i : K →+* k) (P : K[X]) :
    kernel (prodMap f g) i P = kernel f i P + kernel g i P := by
  let e (S : Submodule k V) (T : Submodule k W) : (S.prod T) ≃ₗ[k] S × T :=
    { toFun := fun x ↦ (⟨_, x.property.1⟩, ⟨_, x.property.2⟩)
      invFun := fun x ↦ ⟨(x.1, x.2), x.1.property, x.2.property⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
  have h (p : k[X]) : aeval (prodMap f g) p = prodMap (aeval f p) (aeval g p) := by
    rw [show prodMap f g = prodMapAlgHom k V W (f,g) from rfl, aeval_algHom_apply, aeval_prod]
    rfl
  unfold kernel
  rw [h, ker_prodMap, (e _ _).finrank_eq, finrank_prod]

theorem Match.prod {V' W' : Type}
    [AddCommGroup V'] [AddCommGroup W'] [Module k V'] [Module k W']
    [FiniteDimensional k V'] [FiniteDimensional k W']
    {f : End k V} {g : End k W} {f' : End k V'} {g' : End k W'} {i j : K →+* k}
    (h : Match f i g j) (h' : Match f' i g' j) :
    Match (prodMap f f') i (prodMap g g') j where
  dim := by rw [finrank_prod, finrank_prod, h.dim, h'.dim]
  kernel_eq P := by rw [kernel_prod, kernel_prod, h.kernel_eq, h'.kernel_eq]

theorem Match.unit (i j : K →+* k) :
    Match (1 : End k k) i (1 : End k k) j where
  dim := rfl
  kernel_eq P := by
    unfold kernel
    apply congrArg (fun S : Submodule k k ↦ finrank k S)
    have h (s : K →+* k) :
        aeval (1 : End k k) (P.map s) = s (P.eval 1) • (1 : End k k) := by
      nth_rw 1 [← show algebraMap k (End k k) (s 1) = 1 by simp]
      rw [aeval_algebraMap_apply, aeval_def, Algebra.algebraMap_self, ←eval,
        eval_map_apply, Algebra.algebraMap_eq_smul_one]
    rw [h, h]
    ext x
    simp

end Algebra

theorem match_poly [PeriodRings] [LocalWDData] [PeriodBounds] [GoodPrimeTheorem]
    {F : Type} [Field F] [NumberField F] {p : ℕ} [Fact p.Prime]
    {U Y : FRep (QpBar p) (AbsGal F)} {i j : AlgClosure ℚ →+* QpBar p}
    (hg : U.Geometric) (hs : U.Simple) (he : U.Effective)
    (hg' : Y.Geometric) (hs' : Y.Simple) (he' : Y.Effective)
    (ht : U.SameTrace i Y j) (hd : U.dim = Y.dim)
    (v : FinPlace F) (hv : v.p.val = p) (g : LocalWeil v.Comp) (hp : 0 < WeilDegree.deg g) :
    Ranks.Match ((U.wd v).coinv.ρ g) i ((Y.wd v).coinv.ρ g) j := by
  obtain ⟨E,h⟩ := (GoodPrimeTheorem.simple hg hs).integralBound he i
  obtain ⟨E',h'⟩ := (GoodPrimeTheorem.simple hg' hs').integralBound he' j
  have r := PeriodBounds.ranks hg hs he hg' hs' he' (h.mono (Nat.le_ceil _)) ht hd v hv g hp
  have s := PeriodBounds.ranks hg' hs' he' hg hs he
    (h'.mono (Nat.le_ceil _)) ht.symm hd.symm v hv g hp
  have d : (U.wd v).coinv.dim = (Y.wd v).coinv.dim := by
    have e := le_antisymm (s 0 0).2 (r 0 0).2
    rw [nullity, nullity, Nat.cast_zero, End.genEigenspace_zero, End.genEigenspace_zero] at e
    simpa using e
  exact ⟨d, kernel_eq d (fun x n ↦ le_antisymm (s x n).1 (r x n).1)⟩

end OAI.NumberTheory.Langlands.WeightMonodromy.Ranks
