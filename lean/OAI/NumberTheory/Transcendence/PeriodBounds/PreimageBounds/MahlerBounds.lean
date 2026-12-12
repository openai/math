module

public import OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling.Sampling
public import OAI.NumberTheory.Transcendence.PeriodBounds.ReturnBounds.Heights.PolynomialNorms
import OAI.NumberTheory.Transcendence.PeriodBounds.PreimageBounds.LinearForms
import OAI.NumberTheory.Transcendence.Arith.AlgHeight.Mv
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra
import Mathlib.RingTheory.TensorProduct.MvPolynomial
import Mathlib.FieldTheory.Normal.Closure


namespace OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling

open Arith MvPolynomial Real
open ReturnBounds.Heights (Disks)

namespace MahlerIdentities

/-! ## Invariance under field extension and renaming -/

variable {ι κ K L : Type} [Field K] [Field L]

private lemma ma_map' [Finite ι] [NumberField K] [NumberField L]
    (f : K →+* L) (P : MvPolynomial ι K) : ma (P.map f) = ma P := by
  rw [ma_eq_mean, ma_eq_mean, ← Emb.mean_comap f (light_localMa P)]
  refine congrArg (Emb.mean L) (funext ?_)
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, map_map]
    rfl
  · rw [localMa_finite _ (by simp), localMa_finite _ (by simp), Emb.logs_comap]
    exact congrArg _ (funext fun _ => coeff_map _ _ _)

private lemma ma_rename' [ArchMahlerLaws] [Finite ι] [Finite κ] [NumberField K]
    {f : ι → κ} (hf : Function.Injective f) (P : MvPolynomial ι K) :
    ma (rename f P) = ma P := by
  rw [ma_eq_mean, ma_eq_mean]
  refine congrArg (Emb.mean K) (funext ?_)
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, localMa_arch, map_rename, ArchMahlerLaws.arch_rename hf]
  · rw [localMa_finite _ (by simp), localMa_finite _ (by simp)]
    refine logs_coeff_eq _ _ _ (finiteRange_mvCoeff P) ?_
      (fun j => ⟨_, coeff_rename_mapDomain _ hf P j⟩)
    intro d hd
    obtain ⟨j, rfl, -⟩ := coeff_rename_ne_zero _ _ _ hd
    exact ⟨j, (coeff_rename_mapDomain _ hf P j).symm⟩

/-! ## Multiplicativity -/

attribute [local instance] primes_fact

open ReturnBounds.Heights in
private lemma cp (disks : Disks) [Fintype ι] (P : MvPolynomial ι K)
    (p : Nat.Primes) (σ : K →+* closureAt (some p)) :
    let v : Emb K := ⟨some p, σ⟩
    let f : K →+* ℂ_[p.val] := v.cHom
    localMa P v = log (peak 0 (fun _ => 1) (P.map f)) := by
  intro v f
  have h := (disks.padic p.val 0 1 zero_lt_one).2.max_weighted (P.map f)
  have e : weighted 0 1 (P.map f) = fun d => v.abv (P.coeff d) := by
    funext d
    simp [weighted, centered, coeff_map]
    exact v.norm_cHom (P.coeff d)
  rw [e] at h
  rw [localMa_finite _ (by simp [v]), Emb.logs]
  exact congrArg log h.csSup_eq

private lemma map_ne {f : K →+* L} {P : MvPolynomial ι K} (hp : P ≠ 0) : P.map f ≠ 0 :=
  (map_ne_zero_iff _ (MvPolynomial.map_injective f f.injective)).mpr hp

private lemma ma_mul' [ArchMahlerLaws] (disks : Disks) [Finite ι] [NumberField K]
    {P Q : MvPolynomial ι K} (hp : P ≠ 0) (hq : Q ≠ 0) :
    ma (P * Q) = ma P + ma Q := by
  rw [ma_eq_mean, ma_eq_mean, ma_eq_mean, ← Emb.mean_add]
  refine congrArg (Emb.mean K) (funext ?_)
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, localMa_arch, localMa_arch, map_mul]
    exact ArchMahlerLaws.arch_mul (map_ne hp) (map_ne hq)
  · let := Fintype.ofFinite ι
    obtain ⟨d, g⟩ := disks.padic p.val (0 : ι → _) 1 zero_lt_one
    rw [cp disks, cp disks, cp disks, map_mul, g.mul]
    exact log_mul (d.pos _ (map_ne hp)).ne' (d.pos _ (map_ne hq)).ne'

/-! ## Constants and nonnegativity -/

section
variable [ArchMahlerLaws] [Finite ι] [NumberField K]

private lemma ma_C' (c : K) : ma (C c : MvPolynomial ι K) = 0 := by
  rw [ma_eq_mean, ← Emb.product_formula c]
  refine congrArg (Emb.mean K) (funext ?_)
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, map_C, ArchMahlerLaws.arch_C]; rfl
  · rw [localMa_finite _ (by simp), ← Emb.logs_const (ι := Unit)]
    refine logs_coeff_eq _ _ _ Set.finite_range_const ?_ (fun _ => ⟨0, coeff_zero_C _⟩)
    classical
    intro d hd
    by_cases e : 0 = d
    · subst d
      exact ⟨(), (coeff_zero_C _).symm⟩
    · simp [coeff_C, e] at hd

private lemma ma_zero' : ma (0 : MvPolynomial ι K) = 0 := by
  simpa using ma_C' (ι := ι) (0 : K)

private lemma ma_nonneg' (P : MvPolynomial ι K) : 0 ≤ ma P := by
  rcases eq_or_ne P 0 with rfl | hp
  · exact ma_zero'.ge
  -- A maximal-weight coefficient provides a lower bound at every place.
  obtain ⟨w, hw⟩ := ArchMahlerLaws.exists_weight P.support
  obtain ⟨d, hd, hm⟩ := Finset.exists_max_image P.support (Finsupp.weight w)
    (support_nonempty.mpr hp)
  rw [← Emb.product_formula (P.coeff d), ma_eq_mean]
  refine Emb.mean_mono (Emb.light_log _) (light_localMa _) fun v =>
    (log_le_iff_le_exp (v.abv.pos (mem_support_iff.mp hd))).mpr ?_
  rcases v with ⟨_|p, σ⟩
  · rw [localMa_arch]
    change ‖σ (P.coeff d)‖ ≤ _
    rw [← coeff_map]
    refine ArchMahlerLaws.coeff_le_exp_arch d w ?_
    rw [support_map_of_injective _ σ.injective]
    exact fun e he hne => lt_of_le_of_ne (hm e he) fun h => hne (hw he hd h)
  · rw [localMa_finite _ (by simp)]
    exact Emb.abv_le_exp_logs _ (finiteRange_mvCoeff P) d

end

/-! ## Integral and primitive polynomials -/

private lemma ma_le' [ArchMahlerLaws] [Finite ι] [NumberField K]
    (P : MvPolynomial ι K) (hp : P ≠ 0) (hi : ∀ d, IsIntegral ℤ (P.coeff d)) {B : ℝ}
    (h : ∀ (σ : K →+* ℂ) θ, ‖eval (phase θ) (P.map σ)‖ ≤ Real.exp B) :
    ma P ≤ B := by
  rw [ma_eq_mean, ← Emb.mean_arch (K := K) B]
  refine Emb.mean_mono (light_localMa _) (Emb.light_arch _) ?_
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch]
    exact exp_le_exp.mp (ArchMahlerLaws.exp_arch_le (map_ne hp) (h σ))
  · rw [localMa_finite _ (by simp), Emb.arch, ite_eq_right (by simp)]
    have hn : P.coeff ≠ 0 :=
      fun e => hp (MvPolynomial.ext _ _ fun d => congrFun e d)
    refine Emb.logs_le _ hn fun d => ?_
    rw [exp_zero]
    exact (Emb.isIntegral_iff _).mp (hi d) _ (by simp)

/-- Primitive integer coefficients give finite Gauss norm 1: for each p,
pick a coefficient prime to p. Relatedly compare
`Mathlib.NumberTheory.Height.NumberField` (rational primitive Fintype
height) and `Arith.AlgHeight.Mahler` (univariate). -/
private lemma ma_primitive' [Finite ι] (P : MvPolynomial ι ℤ) (hp : Primitive P) :
    ma (P.map (Int.castRingHom ℚ)) = arch (P.map (Int.castRingHom ℂ)) := by
  rw [ma_eq_mean, ← Emb.mean_arch (K := ℚ) (arch _)]
  refine congrArg (Emb.mean ℚ) (funext ?_)
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, map_map, Subsingleton.elim (σ.comp _) (Int.castRingHom ℂ)]
    rfl
  rw [localMa_finite _ (by simp), Emb.logs, Emb.arch, ite_eq_right (by simp)]
  convert log_one using 2
  apply le_antisymm
  · apply ciSup_le
    intro d
    erw [coeff_map, Int.coe_castRingHom]
    exact (Emb.isNonarchimedean ⟨some p, σ⟩ (by simp)).apply_intCast_le_one
      (by simp) (map_one _) (AbsoluteValue.map_neg _)
  · have hp' : Prime (p.val : ℤ) := Nat.prime_iff_prime_int.mp p.property
    obtain ⟨d, hd⟩ := not_forall.mp (mt (hp _) hp'.not_isUnit)
    refine LE.le.trans ?_ (le_ciSup (finiteRange_map (finiteRange_mvCoeff _) _).bddAbove d)
    change 1 ≤ (Emb.abv ⟨some p, σ⟩) (AddMonoidAlgebra.coeff (P.map (Int.castRingHom ℚ)) d)
    rw [coeff_map, Int.coe_castRingHom]
    change 1 ≤ ‖σ ((P.coeff d : ℤ) : ℚ)‖
    rw [map_intCast, ← map_intCast (algebraMap ℚ_[p.val] (PadicAlgCl p.val)), norm_algebraMap']
    exact le_of_not_gt fun h => hd (Padic.norm_intCast_lt_one_iff.mp h)

/-! ## Linear comparison -/

section
variable [ArchMahlerLaws] [Fintype ι]

private lemma linear_lower (x : ι → ℂ) (i : ι) :
    ‖x i‖ ≤ Real.exp (arch (linear x)) := by
  classical
  rw [← coeff_single_linear x i]
  refine ArchMahlerLaws.coeff_le_exp_arch _ (fun j => if j = i then 1 else 0) ?_
  intro d hd
  obtain ⟨j, rfl⟩ := single_of_coeff_linear_ne (mem_support_iff.mp hd)
  intro h
  have : j ≠ i := by rintro rfl; exact h rfl
  simp [Finsupp.weight_single, this]

private lemma linear_upper {x : ι → ℂ} (hx : x ≠ 0) :
    Real.exp (arch (linear x)) ≤ ∑ i, ‖x i‖ := by
  refine ArchMahlerLaws.exp_arch_le (linear_ne_zero hx) fun θ => ?_
  simp only [linear, map_sum, map_mul, eval_C, eval_X]
  refine norm_sum_le_of_le _ fun i _ => ?_
  simp [phase]

variable [NumberField K]

private lemma lower (x : ι → K) :
    projectiveHeight x ≤ ma (linear x) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [linear_zero, ma_zero']
  rw [ma_eq_mean, ← Emb.mean_logs (Set.finite_range x)]
  refine Emb.mean_mono (Emb.light_logs (Set.finite_range x)) (light_localMa _) ?_
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, map_linear]
    exact Emb.logs_le _ hx (linear_lower _)
  · exact (localMa_linear_finite x (by simp)).ge

private lemma upper (x : ι → K) :
    ma (linear x) ≤ projectiveHeight x + Real.log (Fintype.card ι) := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [linear_zero, ma_zero', Real.log_natCast_nonneg]
  rw [ma_eq_mean, ← Emb.mean_logs (Set.finite_range x), ← Emb.mean_arch (K := K) (log _),
    ← Emb.mean_add]
  refine Emb.mean_mono (light_localMa _) ((Emb.light_logs (Set.finite_range x)).add
    (Emb.light_arch _)) ?_
  rintro ⟨_|p, σ⟩
  · rw [localMa_arch, map_linear, Emb.arch, ite_eq_left rfl, ← exp_le_exp, exp_add, mul_comm]
    have hn : σ ∘ x ≠ 0 := fun e => hx (funext fun i => σ.injective
      ((congrFun e i).trans (map_zero σ).symm))
    refine (linear_upper hn).trans ?_
    refine (Finset.sum_le_card_nsmul _ _ _
      (fun i _ => Emb.abv_le_exp_logs ⟨none, σ⟩ (Set.finite_range x) i)).trans ?_
    rw [nsmul_eq_mul, Finset.card_univ]
    exact mul_le_mul_of_nonneg_right (le_exp_log _) (exp_pos _).le
  · rw [localMa_linear_finite _ (by simp), Emb.arch, ite_eq_right (by simp), add_zero]

end

/-! ## Charging conjugate factors -/

-- Divisibility can be tested after any field extension.
-- Adapts `OAI.NumberTheory.Transcendence.MumfordTate.E.Recognition` (likewise `OAI.NumberTheory.Transcendence.PadicSchanuel.Geometry.AlgebraicGeometry`)
-- and the divisibility argument as in `Modularity.LLC.Model.Rigid`.
attribute [local instance] algebraMvPolynomial in
private lemma descend [Algebra K L] {P Q : MvPolynomial ι K}
    (h : P.map (algebraMap K L) ∣ Q.map (algebraMap K L)) : P ∣ Q := by
  have : Module.FaithfullyFlat (MvPolynomial ι K) (MvPolynomial ι L) :=
    Module.FaithfullyFlat.of_linearEquiv _ _
      (Algebra.IsPushout.equiv K (MvPolynomial ι K) L (MvPolynomial ι L)).symm.toLinearEquiv
  rw [← Ideal.mem_span_singleton,
    ← Ideal.comap_map_eq_self_of_faithfullyFlat (B := MvPolynomial ι L) (Ideal.span {P}),
    Ideal.map_span, Set.image_singleton, Ideal.mem_comap, Ideal.mem_span_singleton]
  exact h

section

variable [NumberField K] [ArchMahlerLaws]

private lemma factor (disks : Disks) [Finite ι] {P Q : MvPolynomial ι K}
    (hq : Q ≠ 0) (h : P ∣ Q) : ma P ≤ ma Q := by
  obtain ⟨R, rfl⟩ := h
  obtain ⟨hp, hr⟩ := mul_ne_zero_iff.mp hq
  rw [ma_mul' disks hp hr]
  exact le_add_of_nonneg_right (ma_nonneg' _)

/-- Additivity for products of factors of the same height. -/
private lemma prod (disks : Disks) [Finite ι] (f : κ → MvPolynomial ι K)
    (s : Finset κ) (a : ℝ) (h : ∀ i, ma (f i) = a) (hne : ∏ i ∈ s, f i ≠ 0) :
    ma (∏ i ∈ s, f i) = s.card * a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using ma_C' (ι := ι) (1 : K)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi] at hne ⊢
    obtain ⟨h₁, h₂⟩ := mul_ne_zero_iff.mp hne
    rw [ma_mul' disks h₁ h₂, h, ih h₂, Finset.card_insert_of_notMem hi, Nat.cast_add,
      Nat.cast_one, add_mul, one_mul, add_comm]

private lemma orbit (disks : Disks)
    [Fintype ι] [NumberField L] [Algebra K L]
    (F : Type) [Field F] [IsAlgClosed F] [Algebra K F]
    (x : ι → L) {P : MvPolynomial ι K} (hp : P ≠ 0) :
    let u := ∏ σ : L →ₐ[K] F, linear (σ ∘ x)
    let p := P.map (algebraMap K F)
    (u ∣ p → Module.finrank K L * ma (linear x) ≤ ma P) ∧
      (Associated u p → Module.finrank K L * ma (linear x) = ma P) := by
  -- Work over the finite normal closure inside F.
  let E := IntermediateField.normalClosure K L F
  have : NumberField E := NumberField.of_module_finite K E
  let f (σ : L →ₐ[K] F) :=
    (linear x).map ((normalClosure.algHomEquiv K L F).symm σ).toRingHom
  let w : MvPolynomial ι E := ∏ σ, f σ
  dsimp only
  rw [show (∏ σ : L →ₐ[K] F, linear (σ ∘ x)) = w.map (algebraMap E F) from by
        dsimp only [w, f]
        rw [map_prod]
        exact Finset.prod_congr rfl fun σ _ => by rw [map_map, map_linear]; rfl,
      IsScalarTower.algebraMap_eq K E F, ← map_map, ← ma_map' (algebraMap K E) P]
  let q := P.map (algebraMap K E)
  have hq : q ≠ 0 := map_ne hp
  have cost (hw : w ∣ q) : ma w = Module.finrank K L * ma (linear x) :=
    (prod disks f Finset.univ _ (fun _ => ma_map' _ _) (ne_zero_of_dvd_ne_zero hq hw)).trans
      (by rw [Finset.card_univ, AlgHom.card])
  constructor
  · intro h
    have hw := descend h
    rw [← cost hw]
    exact factor disks hq hw
  · intro h
    have hw := descend h.dvd
    rw [← cost hw]
    exact (factor disks hq hw).antisymm
      (factor disks (ne_zero_of_dvd_ne_zero hq hw) (descend h.symm.dvd))

end

end MahlerIdentities

open MahlerIdentities

public theorem MahlerHeightLaws.of_prerequisites [ArchMahlerLaws] (disks : ReturnBounds.Heights.Disks) : MahlerHeightLaws := {
  ma_nonneg := ma_nonneg'
  ma_mul := ma_mul' disks
  ma_map := ma_map'
  ma_C := ma_C'
  ma_rename := ma_rename'
  ma_primitive := ma_primitive'
  arch_linear_lower := linear_lower
  arch_linear_upper := linear_upper
  ma_linear_lower := lower
  ma_linear_upper := upper
  ma_le := ma_le'
  ma_orbit := orbit disks
}

end OAI.NumberTheory.Transcendence.PeriodBounds.MahlerSampling
