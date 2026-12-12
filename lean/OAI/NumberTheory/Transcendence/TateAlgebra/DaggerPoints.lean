module

public import OAI.NumberTheory.Transcendence.TateAlgebra.Division
public import Mathlib.RingTheory.Jacobson.Ring
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.Filtration
import Mathlib.RingTheory.MvPolynomial.Ideal
import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Substitution
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Points of the Washnitzer algebra

* Noetherian, Jacobson, residue fields finite over the base.
  Use the shear/division lemmas: quotient (by a nonzero
  ideal) finite over the smaller W; Jacobson radical zero by
  producing nonunits with a dominant term.
* Evaluation at points with nilpotents. Existence (substitution),
  uniqueness, continuity without automatic-continuity theorems.
* Criterion for reducedness suited to detecting by points on a
  quotient of W: essentially a formal lifting condition suffices.
  The direction we need can be shown just by lifting Artin-points
  through truncated polynomial rings of high order, plus Krull
  intersection.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.TateAlgebra

open Filter Topology

variable {ι : Type*}
variable {K : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]

namespace T

variable {r : Radius}

omit [CompleteSpace K] in
instance : Nontrivial (T ι K r) :=
  ⟨1,0,norm_pos_iff.mp (by simp)⟩

lemma shift_X_pow_mul (d : ℕ) (f : T (Option ι) K r) :
    shift d (X none ^ d * f) = f := by
  classical
  induction f using induction with
  | closed => exact isClosed_eq (by fun_prop) continuous_id
  | add _ _ h h' => rw [mul_add, map_add, h, h']
  | monomial a e =>
    rw [mul_smul_comm, map_smul, ← mon_single, ← mon_add, shift, lift_mon, term]
    have eq : (Finsupp.single none d + e).some = e.some := by ext; simp
    rw [eq, map_mon, mon_option X e]
    simp

lemma shift_one {d : ℕ} (hd : 0 < d) : shift d (1 : T (Option ι) K r) = 0 := by
  rw [← mon_zero X, shift, lift_mon, term, ite_eq_right (by simpa using hd.ne')]

lemma not_isUnit {f : T (Option ι) K r} {d : ℕ} (hd : 0 < d)
    (hf : ‖f - X none ^ d‖ < (r : ℝ) ^ d) :
    ¬ IsUnit f := by
  rintro h
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  have e : shift d ((X none ^ d - f) * g) = g := by
    rw [sub_mul, map_sub, shift_X_pow_mul, hg, shift_one hd, sub_zero]
  have hg' : 0 < ‖g‖ := norm_pos_iff.mpr (by rintro rfl; rw [mul_zero] at hg; exact zero_ne_one hg)
  have lt : ‖shift d ((X none ^ d - f) * g)‖ < ‖g‖ := by
    refine (norm_shift ..).trans_lt ((inv_mul_lt_iff₀ (pow_pos r.property d)).mpr <|
      (norm_mul_le ..).trans_lt (mul_lt_mul_of_pos_right ?_ hg'))
    rwa [norm_sub_rev]
  rw [e] at lt
  exact lt_irrefl _ lt

end T

namespace W

omit [CompleteSpace K] in
lemma toW_injective {r : Radius} (hr : 1 < r) :
    Function.Injective (toW (ι := ι) (K := K) hr) := by
  intro f g h
  apply T.res_injective hr.le
  rw [← incl_toW hr, ← incl_toW hr, h]

lemma Dominant.not_isUnit {f : W (Option ι) K} {d : ℕ}
    (hf : Dominant f d) (hd : 0 < d) : ¬ IsUnit f := by
  intro h
  obtain ⟨g,hg⟩ := isUnit_iff_exists_inv.mp h
  obtain ⟨r,⟨hr,f',rfl,h'⟩,_,g',rfl⟩ := (hf.and (eventually_lift g)).exists
  exact T.not_isUnit hd h' (isUnit_iff_exists_inv.mpr ⟨g', toW_injective hr (by rw [map_mul, hg, map_one])⟩)

omit [CompleteSpace K] in
lemma Dominant.mul_X_add_one {f : W (Option ι) K} {d : ℕ}
    (hf : Dominant f d) : Dominant (f * X none + 1) (d+1) := by
  filter_upwards [hf] with r ⟨hr,g,hg,h⟩
  refine ⟨hr,g * T.X none + 1, by simp [hg], ?_⟩
  rw [pow_succ (T.X none), add_sub_right_comm, ← sub_mul]
  refine (T.norm_add_le_max ..).trans_lt (max_lt ?_ ?_)
  · rw [pow_succ]
    refine (norm_mul_le ..).trans_lt ?_
    rw [T.norm_X]
    exact mul_lt_mul_of_pos_right h r.property
  · rw [norm_one]
    exact one_lt_pow₀ hr (Nat.succ_ne_zero _)

lemma jacobson_bot [Finite ι] : (⊥ : Ideal (W (Option ι) K)).jacobson = ⊥ := by
  refine bot_unique fun f hf => Ideal.mem_bot.mpr ?_
  by_contra hn
  obtain ⟨σ,b,d,hd⟩ := exists_dominant hn
  have hu := (Ideal.mem_jacobson_bot.mp hf (σ.symm (b • X none))).map σ
  rw [map_add, map_one, map_mul, AlgEquiv.apply_symm_apply, mul_smul_comm, ← smul_mul_assoc] at hu
  exact hd.mul_X_add_one.not_isUnit (Nat.succ_pos _) hu

lemma finite_of_expansion {A B : Type*} [CommRing A] [CommRing B]
    (φ : A →+* B) (s : Finset ℕ) (e : ℕ → B)
    (h : ∀ x, ∃ c : ℕ → A, x = ∑ i ∈ s, e i * φ (c i)) :
    φ.Finite := by
  classical
  let := φ.toAlgebra
  refine ⟨s.image e, top_unique (fun x _ => ?_)⟩
  obtain ⟨c,rfl⟩ := h x
  refine Submodule.sum_mem _ fun i hi => ?_
  rw [mul_comm]
  change c i • e i ∈ _
  exact Submodule.smul_mem _ _ (Submodule.subset_span (Finset.mem_image_of_mem _ hi))

lemma smaller_aux {L A B : Type*} [CommRing L] [CommRing A] [CommRing B]
    [Algebra L A] [Algebra L B] {I : Ideal B} {f : B} (hf : f ∈ I)
    (ρ : A →ₐ[L] B) (σ : B ≃ₐ[L] B) (b : L) (d : ℕ) (e : ℕ → B)
    (h : ∀ g, ∃ q, ∃ c : ℕ → A, g = (b • σ f) * q + ∑ i ∈ Finset.range d, e i * ρ (c i)) :
    ∃ φ : A →ₐ[L] B ⧸ I, φ.Finite := by
  let ψ := (Ideal.Quotient.mkₐ L I).comp σ.symm.toAlgHom
  refine ⟨ψ.comp ρ, finite_of_expansion _ (Finset.range d)
    (fun i => ψ (e i)) ?_⟩
  have surj : Function.Surjective ψ :=
    (Ideal.Quotient.mkₐ_surjective L I).comp σ.symm.surjective
  have h0 : ψ (b • σ f) = 0 := by
    rw [map_smul]
    change b • Ideal.Quotient.mk I (σ.symm (σ f)) = 0
    rw [AlgEquiv.symm_apply_apply, Ideal.Quotient.eq_zero_iff_mem.mpr hf, smul_zero]
  intro y
  obtain ⟨g,rfl⟩ := surj y
  obtain ⟨q,c,hg⟩ := h g
  refine ⟨c, ?_⟩
  rw [hg, map_add, map_mul, h0, zero_mul, zero_add, map_sum]
  simp only [map_mul, AlgHom.toRingHom_eq_coe, RingHom.coe_coe, AlgHom.comp_apply]

lemma smaller [Finite ι] {I : Ideal (W (Option ι) K)} (hI : I ≠ ⊥) :
    ∃ φ : W ι K →ₐ[K] W (Option ι) K ⧸ I, φ.Finite := by
  obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hI
  obtain ⟨σ,b,d,hd⟩ := exists_dominant hn
  exact smaller_aux hf (rename some) σ b d (fun i => X none ^ i) hd.divide

section

universe u

@[elab_as_elim]
lemma varInduction {P : (ι : Type u) → [Finite ι] → Prop}
    (equiv : ∀ {ι κ} [Finite ι] [Finite κ], ι ≃ κ → P ι → P κ)
    (empty : P PEmpty)
    (option : ∀ {ι} [Finite ι], P ι → P (Option ι))
    (ι : Type u) [Finite ι] : P ι := by
  let := Fintype.ofFinite ι
  refine Fintype.induction_empty_option (P := fun α _ => P α) ?_ empty (fun _ => option) ι
  intro α β _ e ih
  have : Finite α := Finite.of_equiv _ e.symm
  exact equiv e ih

end

lemma surj_empty [IsEmpty ι] :
    Function.Surjective (algebraMap K (W ι K)) := by
  have h : ∀ i : ι, ‖(0 : K)‖ ≤ 1 := by simp
  intro f
  refine ⟨eval h f, ?_⟩
  exact map_unique ((Algebra.ofId K _).comp (eval h)) (.id _ _)
    (cont_comp (continuous_algebraMap ..) (continuous_eval h)) continuous_id isEmptyElim f

def emptyEquiv [IsEmpty ι] : K ≃ₐ[K] W ι K :=
  .ofBijective (Algebra.ofId K _) ⟨(Algebra.ofId K _).injective, surj_empty⟩

lemma noeth_of_finite {A B : Type*} [CommRing A] [CommRing B] [IsNoetherianRing A]
    {φ : A →+* B} (hf : φ.Finite) : IsNoetherianRing B := by
  let := φ.toAlgebra
  have : Module.Finite A B := hf
  exact .of_finite A B

instance [Finite ι] : IsNoetherianRing ↥(wash ι K) := by
  refine varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih
    exact isNoetherianRing_of_ringEquiv _ (renameEquiv e).toRingEquiv
  · exact isNoetherianRing_of_ringEquiv K emptyEquiv.toRingEquiv
  · intro ι _ ih
    refine (isNoetherianRing_iff_ideal_fg _).mpr fun I => ?_
    by_cases h : I = ⊥
    · exact h.symm ▸ Submodule.fg_bot
    obtain ⟨f,hf,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h
    let J := Ideal.span {f}
    obtain ⟨φ,hφ⟩ := smaller (I := J) (mt Ideal.span_singleton_eq_bot.mp hn)
    have := noeth_of_finite (φ := φ.toRingHom) hφ
    refine Ideal.fg_of_fg_map_of_fg_inf_ker_of_surjective (isNoetherian_def.mp inferInstance _)
      ?_ (Ideal.Quotient.mk_surjective (I := J))
    rw [Ideal.mk_ker, inf_of_le_right (show J ≤ I from I.span_singleton_le_iff_mem.mpr hf)]
    exact Submodule.fg_span_singleton _

instance [Finite ι] : IsJacobsonRing ↥(wash ι K) := by
  refine varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih
    exact (isJacobsonRing_iso (renameEquiv (K := K) e).toRingEquiv).mp ih
  · exact (isJacobsonRing_iso (emptyEquiv (ι := PEmpty) (K := K)).toRingEquiv).mp inferInstance
  · intro ι _ ih
    refine isJacobsonRing_iff_prime_eq.mpr fun P hP => ?_
    by_cases h : P = ⊥
    · rw [h]; exact jacobson_bot
    obtain ⟨φ,hφ⟩ := smaller h
    have hy := isJacobsonRing_of_isIntegral' φ.toRingHom (RingHom.Finite.to_isIntegral hφ)
    exact Ideal.jacobson_eq_iff_jacobson_quotient_eq_bot.mpr
      (isJacobsonRing_iff_prime_eq.mp hy _ (by infer_instance))

lemma max_ker {A B : Type*} [CommRing A] [CommRing B]
    {φ : A →+* B} (hf : φ.Finite) (h : (⊥ : Ideal B).IsMaximal) :
    (RingHom.ker φ).IsMaximal := by
  let := φ.toAlgebra
  have : Module.Finite A B := hf
  exact Ideal.IsMaximal.under A (⊥ : Ideal B)

lemma finite_lift {R A B : Type*} [CommRing R] [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] {φ : A →ₐ[R] B} (hf : φ.Finite) :
    ∃ ψ : A ⧸ RingHom.ker φ →ₐ[R] B, ψ.Finite := by
  refine ⟨Ideal.Quotient.liftₐ _ φ (fun _ => id),
    .of_comp_finite (f := Ideal.Quotient.mkₐ R _) ?_⟩
  exact hf

lemma not_max_bot (i : ι) : ¬ (⊥ : Ideal (W ι K)).IsMaximal := by
  intro h
  have hz : ∀ (_ : ι), ‖(0 : K)‖ ≤ 1 := by simp
  have e := h.eq_of_le (RingHom.ker_ne_top (eval hz)) bot_le
  have : (X i : W ι K) ∈ (⊥ : Ideal (W ι K)) := by
    rw [e, RingHom.mem_ker, eval_X]
  exact (norm_pos_iff.mp (by rw [norm_X]; exact zero_lt_one)) (Ideal.mem_bot.mp this)

lemma finite_field [Finite ι] {B : Type*} [CommRing B] [Algebra K B]
    (h : (⊥ : Ideal B).IsMaximal) :
    ∀ φ : W ι K →ₐ[K] B, φ.Finite → Module.Finite K B := by
  refine varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih φ hf
    exact ih _ (hf.comp (.of_surjective (renameEquiv (K := K) e).toAlgHom (renameEquiv (K := K) e).surjective))
  · intro φ hf
    have h' := hf.comp (.of_surjective (Algebra.ofId K _) surj_empty)
    rw [Subsingleton.elim (φ.comp _) (Algebra.ofId K B)] at h'
    exact RingHom.finite_algebraMap.mp h'
  · intro ι _ ih φ hf
    have hm : (RingHom.ker φ).IsMaximal := max_ker (φ := φ.toRingHom) hf h
    obtain ⟨θ,hθ⟩ := smaller (I := RingHom.ker φ) (fun e => not_max_bot none (e ▸ hm))
    obtain ⟨ψ,hψ⟩ := finite_lift hf
    exact ih _ (hψ.comp hθ)

lemma finite_field' [Finite ι] {B : Type*} [CommRing B] [Algebra K B] (h : IsField B)
    (φ : W ι K →ₐ[K] B) (hf : Function.Surjective φ) :
    Module.Finite K B :=
  finite_field (by let := h.toField; infer_instance) φ (.of_surjective φ hf)

lemma unit_of_small {f : W ι K} (hf : ‖f‖ < 1) : IsUnit (1 - f) := by
  obtain ⟨a,ha,ha'⟩ := exists_between hf
  obtain ⟨r,hr,g,rfl,hg⟩ := (eventually_norm f ha).exists
  simpa using (isUnit_one_sub_of_norm_lt_one (hg.trans_lt ha')).map (toW hr)

lemma norm_apply_le (φ : W ι K →ₐ[K] K) (f : W ι K) : ‖φ f‖ ≤ ‖f‖ := by
  by_contra! h
  have p := (norm_nonneg _).trans_lt h
  have hu : IsUnit (1 - (φ f)⁻¹ • f) := by
    apply unit_of_small
    rwa [norm_smul, norm_inv, inv_mul_lt_iff₀ p, mul_one]
  exact (hu.map φ).ne_zero (by simp [norm_pos_iff.mp p])

lemma continuous_apply (φ : W ι K →ₐ[K] K) : Continuous φ :=
  (φ.toLinearMap.mkContinuous 1 (fun f => (norm_apply_le φ f).trans (one_mul _).ge)).continuous

lemma apply_eq_eval (φ : W ι K →ₐ[K] K) (x : ι → K) (hx : ∀ i, ‖x i‖ ≤ 1)
    (he : ∀ i, φ (X i) = x i) :
    φ = eval hx :=
  AlgHom.ext (map_unique _ _ (continuous_apply φ) (continuous_eval _) (by simpa))

/-! ## Evaluation with nilpotents -/

variable {A : Type*} [CommRing A] [Algebra K A]

variable (K) in
/-- A scalar of norm ≤1 plus a nilpotent. -/
def Near (x : A) : Prop :=
  ∃ a : K, ‖a‖ ≤ 1 ∧ IsNilpotent (x - algebraMap K A a)

lemma hom_ext_option [Finite ι] (φ ψ : W (Option ι) K →ₐ[K] A)
    (hx : Near K (φ (X none))) (he : φ (X none) = ψ (X none))
    (h : ∀ f, φ (rename some f) = ψ (rename some f)) :
    φ = ψ := by
  obtain ⟨a,ha,k,hk⟩ := hx
  have dvd (n : ℕ) (f : W (Option ι) K) :
      (φ (X none) - algebraMap K A a) ^ n ∣ φ f - ψ f := by
    induction n generalizing f with
    | zero => simp
    | succ n ih =>
      obtain ⟨q,c,rfl⟩ := divide_X_sub ha f
      rw [map_add, map_add, map_mul, map_mul, map_sub, map_sub, h, add_sub_add_right_eq_sub,
        AlgHom.commutes, AlgHom.commutes, ← he, ← mul_sub, pow_succ']
      exact mul_dvd_mul_left _ (ih q)
  exact AlgHom.ext fun f => by simpa [hk, sub_eq_zero] using dvd k f

lemma hom_ext [Finite ι] :
    ∀ φ ψ : W ι K →ₐ[K] A, (∀ i, Near K (φ (X i))) → (∀ i, φ (X i) = ψ (X i)) → φ = ψ := by
  refine varInduction ?_ ?_ ?_ ι
  · intro _ _ _ _ e ih φ ψ hx he
    have h := ih (φ.comp (rename e)) (ψ.comp (rename e)) (by simpa using fun i => hx (e i))
      (by simp [he])
    refine AlgHom.ext fun f => ?_
    obtain ⟨g,rfl⟩ := (renameEquiv e).surjective f
    exact DFunLike.congr_fun h g
  · intro φ ψ _ _
    refine AlgHom.ext fun f => ?_
    obtain ⟨c,rfl⟩ := surj_empty f
    simp
  · intro ι _ ih φ ψ hx he
    refine hom_ext_option _ _ (hx _) (he _) (DFunLike.congr_fun <|
      ih (φ.comp (rename some)) (ψ.comp (rename some)) ?_ ?_)
    · simpa using fun i => hx (some i)
    · simp [he]

section Nil

open MvPowerSeries

private lemma mp_eval_nil {R B : Type*} [CommRing R] [CommRing B] [Algebra R B] [Finite ι]
    {x : ι → B} (hx : ∀ i, IsNilpotent (x i)) :
    ∃ φ : MvPowerSeries ι R →ₐ[R] B, (∀ i, φ (MvPowerSeries.X i) = x i) ∧
      ∃ (s : Finset (ι →₀ ℕ)) (b : (ι →₀ ℕ) → B),
        ∀ f, φ f = ∑ d ∈ s, MvPowerSeries.coeff d f • b d := by
  let a : ι → MvPowerSeries Unit B := fun i => C (x i)
  have ha : HasSubst a := ⟨by simpa [a], fun _ => Set.toFinite _⟩
  let c : MvPowerSeries Unit B →ₐ[R] B :=
    { constantCoeff with commutes' := fun _ => by simp [MvPowerSeries.algebraMap_apply] }
  refine ⟨c.comp (substAlgHom ha), ?_, ?_⟩
  · intro i
    rw [AlgHom.comp_apply, substAlgHom_X]
    exact constantCoeff_C _
  let b (d : ι →₀ ℕ) := constantCoeff (d.prod fun i n => a i ^ n)
  let g : MvPowerSeries ι R := fun _ => 1
  have fin : (Function.support b).Finite := by
    have hg d : MvPowerSeries.coeff d g = 1 := rfl
    simpa only [hg, one_smul, coeff_zero_eq_constantCoeff_apply] using!  coeff_subst_finite ha g 0
  refine ⟨fin.toFinset,b,fun f => ?_⟩
  rw [AlgHom.comp_apply, substAlgHom_apply]
  refine (constantCoeff_subst ha f).trans (finsum_eq_sum_of_support_subset _ ?_)
  intro d hd
  refine fin.mem_toFinset.mpr (fun h => hd ?_)
  change MvPowerSeries.coeff d f • b d = 0
  rw [h, smul_zero]

end Nil

omit [CompleteSpace K] in
lemma continuous_coeff (d : ι →₀ ℕ) : Continuous (coeff d : W ι K → K) :=
  (T.coeffCLM d).continuous.comp continuous_incl

variable [Finite ι]

omit [CompleteSpace K] in
lemma eval_nil {x : ι → A} (hx : ∀ i, IsNilpotent (x i)) :
    ∃ φ : W ι K →ₐ[K] A, (∀ i, φ (X i) = x i) ∧
      ∀ [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul K A], Continuous φ := by
  obtain ⟨φ,hφ,s,b,hb⟩ := mp_eval_nil (R := K) hx
  let ψ := φ.comp (T.series.comp incl)
  refine ⟨ψ, ?_, ?_⟩
  · intro i
    dsimp only [ψ]
    rw [AlgHom.comp_apply, AlgHom.comp_apply, incl_X, T.series_X, hφ]
  · intro _ _ _
    have e : ⇑ψ = fun f => ∑ d ∈ s, coeff d f • b d :=
      funext fun f => hb (T.series (incl f))
    rw [e]
    exact continuous_finsetSum _ fun _ _ => (continuous_coeff _).smul continuous_const

lemma eval_near {x : ι → A} (hx : ∀ i, Near K (x i)) :
    ∃ φ : W ι K →ₐ[K] A, (∀ i, φ (X i) = x i) ∧
      ∀ [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul K A], Continuous φ := by
  choose a ha hn using hx
  obtain ⟨φ,hφ,hc⟩ := eval_nil (K := K) hn
  have hy (i) : ‖X i + algebraMap K (W ι K) (a i)‖ ≤ 1 := by
    refine (IsUltrametricDist.norm_add_le_max ..).trans ?_
    simpa [norm_algebraMap'] using ha i
  exact ⟨φ.comp (bind hy), by simp [hφ], fun {_ _ _} => cont_comp hc (continuous_bind hy)⟩

/-- Evaluation on coordinates which are scalars of norm ≤ 1 up to nilpotents. -/
def realize {x : ι → A} (hx : ∀ i, Near K (x i)) : W ι K →ₐ[K] A :=
  (eval_near hx).choose

@[simp]
lemma realize_X {x : ι → A} (hx : ∀ i, Near K (x i)) (i : ι) :
    realize hx (X i) = x i :=
  (eval_near hx).choose_spec.1 i

lemma continuous_of_near [TopologicalSpace A] [ContinuousAdd A] [ContinuousSMul K A]
    (φ : W ι K →ₐ[K] A) (h : ∀ i, Near K (φ (X i))) :
    Continuous φ := by
  obtain ⟨ψ,hψ,hc⟩ := eval_near h
  rw [hom_ext φ ψ h (fun i => (hψ i).symm)]
  exact hc

end W

/-! ## Detection by scalar points -/

universe u v

/-- Formal lifting condition restricted to nilpotent thickenings of a point. -/
def Lifts (k : Type u) [Field k] (D : Type v) [CommRing D] [Algebra k D] : Prop :=
  ∀ {C : Type v} [CommRing C] [Algebra k C] (ε : C →ₐ[k] k), IsNilpotent (RingHom.ker ε) →
    ∀ {B : Type (max u v)} [CommRing B] [Algebra k B] (p : B →ₐ[k] C), Function.Surjective p →
      IsNilpotent (RingHom.ker p) → ∀ f : D →ₐ[k] C,
        ∃ g : D →ₐ[k] B, p.comp g = f

namespace Lifts

variable {k : Type u} [Field k]

open MvPolynomial

private lemma pow_order (f : MvPolynomial ι k) (n : ℕ) :
    f ∈ idealOfVars ι k ^ n ↔ n ≤ MvPowerSeries.order (f : MvPowerSeries ι k) := by
  rw [mem_pow_idealOfVars_iff']
  refine ⟨fun h => MvPowerSeries.nat_le_order (by simpa), fun h d hd => ?_⟩
  simpa using MvPowerSeries.coeff_of_lt_order
    ((Nat.cast_lt.mpr hd).trans_le h)

private lemma peel {f : MvPolynomial ι k} {n e : ℕ} (he : 0 < e)
    (h : f ^ e ∈ idealOfVars ι k ^ (e*n)) :
    f ∈ idealOfVars ι k ^ n := by
  have pow (g : MvPowerSeries ι k) (m : ℕ) (hm : 0 < m) :
      (g ^ m).order = m * g.order := by
    induction m,hm using Nat.le_induction with
    | base => simp
    | succ _ _ ih => rw [pow_succ, MvPowerSeries.order_mul, ih, Nat.cast_succ, add_mul, one_mul]
  rw [pow_order, coe_pow, pow _ _ he, Nat.cast_mul] at h
  rw [pow_order]
  generalize (f : MvPowerSeries ι k).order = d at *
  cases d with
  | top => exact le_top
  | coe d =>
    have : e*n ≤ e*d := by exact_mod_cast h
    exact_mod_cast le_of_mul_le_mul_left this he

/- Aux: if p : A → B kills a power of an ideal, then descending p gives nil kernel
   if ker p lies in that ideal. -/
private lemma descend {A B : Type*} [CommRing A] [CommRing B] [Algebra k A] [Algebra k B]
    (p : A →ₐ[k] B) {I : Ideal A} {n : ℕ}
    (h : I ^ n ≤ RingHom.ker p) (h' : RingHom.ker p ≤ I) :
    ∃ q : A ⧸ I ^ n →ₐ[k] B,
      (∀ a, q (Ideal.Quotient.mk _ a) = p a) ∧ IsNilpotent (RingHom.ker q) := by
  refine ⟨Ideal.Quotient.liftₐ _ p (fun _ ha => h ha), fun _ => rfl, n, ?_⟩
  change RingHom.ker (Ideal.Quotient.lift (I ^ n) p.toRingHom (fun _ ha => h ha)) ^ n = ⊥
  rw [Ideal.ker_quotient_lift p.toRingHom h, ← Ideal.map_pow, Ideal.map_eq_bot_iff_le_ker, Ideal.mk_ker]
  exact Ideal.pow_right_mono h' _

variable {C : Type v} [CommRing C] [Algebra k C]

private lemma present (ε : C →ₐ[k] k) {n : ℕ} (hn : RingHom.ker ε ^ n = 0) :
    ∃ p : MvPolynomial C k →ₐ[k] C, Function.Surjective p ∧
      idealOfVars C k ^ n ≤ RingHom.ker p ∧ RingHom.ker p ≤ idealOfVars C k := by
  let p := aeval (R := k) (fun x => x - algebraMap k C (ε x))
  refine ⟨p, fun x => ⟨X x + algebraMap k _ (ε x), by simp [p]⟩, ?_, ?_⟩
  · rw [← Ideal.map_eq_bot_iff_le_ker, Ideal.map_pow]
    refine bot_unique (le_trans (Ideal.pow_right_mono ?_ n) hn.le)
    rw [Ideal.map_le_iff_le_comap, idealOfVars, Ideal.span_le, Set.range_subset_iff]
    intro x
    change ε (p (X x)) = 0
    simp [p]
  · have e : Ideal.Quotient.mkₐ k (idealOfVars C k) =
        (Algebra.ofId k _).comp (ε.comp p) := by
      refine algHom_ext fun x => ?_
      simp [p]
    intro f hf
    rw [← Ideal.Quotient.eq_zero_iff_mem]
    change Ideal.Quotient.mkₐ k _ _ = 0
    rw [e, AlgHom.comp_apply, AlgHom.comp_apply, RingHom.mem_ker.mp hf, map_zero, map_zero]

variable {D : Type v} [CommRing D] [Algebra k D]

lemma vanishes (hl : Lifts k D) (ε : C →ₐ[k] k) (hn : IsNilpotent (RingHom.ker ε))
    (f : D →ₐ[k] C) {x : D} (hx : IsNilpotent x) :
    f x = 0 := by
  obtain ⟨e,he,hx⟩ : ∃ e : ℕ, 0 < e ∧ x ^ e = 0 := by
    obtain ⟨e,h⟩ := hx
    exact ⟨e+1, by simp, by rw [pow_succ, h, zero_mul]⟩
  obtain ⟨n,hn⟩ := hn
  obtain ⟨p,hp,h,h'⟩ := present ε hn
  have hn' : n ≤ e*n := Nat.le_mul_of_pos_left n he
  obtain ⟨q,hq,hk⟩ := descend p ((Ideal.pow_le_pow_right hn').trans h) h'
  have surj : Function.Surjective q := by
    intro y
    obtain ⟨a,rfl⟩ := hp y
    exact ⟨_,hq a⟩
  obtain ⟨g,rfl⟩ := hl ε ⟨n,hn⟩ q surj hk f
  obtain ⟨a,ha⟩ := Ideal.Quotient.mk_surjective (g x)
  rw [AlgHom.comp_apply, ← ha, hq]
  apply h
  apply peel he
  rw [← Ideal.Quotient.eq_zero_iff_mem, map_pow, ha, ← map_pow, hx, map_zero]

end Lifts

/-- Maximal ideals are kernels of rational points. -/
def RationalMax (k : Type u) [Field k] (D : Type v) [CommRing D] [Algebra k D] : Prop :=
  ∀ m : Ideal D, m.IsMaximal → ∃ ε : D →ₐ[k] k, m = RingHom.ker ε

section

variable {k : Type u} [Field k] {D : Type v} [CommRing D] [Algebra k D]
open Lifts

lemma Lifts.reduced [IsNoetherianRing D] (hl : Lifts k D) (hr : RationalMax k D) :
    IsReduced D := by
  constructor
  intro x hx
  by_contra h
  let ann := LinearMap.ker (LinearMap.mulRight D x)
  have proper : ann ≠ ⊤ := by
    intro e
    have : 1 ∈ ann := e.symm ▸ Submodule.mem_top
    exact h (by simpa [ann] using this)
  obtain ⟨m,hm,le⟩ := Ideal.exists_le_maximal ann proper
  obtain ⟨ε,hε⟩ := hr m hm
  have mem (n : ℕ) : x ∈ m ^ n := by
    by_cases hn : n = 0
    · simp [hn]
    obtain ⟨q,_,hq⟩ := descend ε (I := m) (n := n)
      ((Ideal.pow_le_self hn).trans hε.le) hε.ge
    exact Ideal.Quotient.eq_zero_iff_mem.mp (hl.vanishes q hq (Ideal.Quotient.mkₐ k _) hx)
  obtain ⟨⟨r,hr⟩,he⟩ := (m.mem_iInf_smul_pow_eq_bot_iff x).mp (by simpa using mem)
  have e : 1 - r ∈ ann := by
    change r * x = x at he
    simp [ann, sub_mul, he]
  exact hm.ne_top ((Ideal.eq_top_iff_one _).mpr (by simpa using add_mem (le e) hr))

lemma RationalMax.detect [IsReduced D] [IsJacobsonRing D] (hr : RationalMax k D)
    {x y : D} (h : ∀ φ : D →ₐ[k] k, φ x = φ y) :
    x = y := by
  rw [← sub_eq_zero, ← Ideal.mem_bot,
      ← Ideal.isRadical_bot.radical, Ideal.radical_eq_jacobson]
  refine Ideal.mem_sInf.mpr fun m hm => ?_
  obtain ⟨φ,rfl⟩ := hr m hm.2
  rw [RingHom.mem_ker, map_sub, h, sub_self]

end

lemma W.rationalMax [IsAlgClosed K] [Finite ι] {D : Type*} [CommRing D] [Algebra K D]
    (p : W ι K →ₐ[K] D) (hp : Function.Surjective p) :
    RationalMax K D := by
  intro m hm
  have := W.finite_field' ((Ideal.Quotient.maximal_ideal_iff_isField_quotient m).mp hm)
    ((Ideal.Quotient.mkₐ K m).comp p) ((Ideal.Quotient.mkₐ_surjective K m).comp hp)
  let φ : D ⧸ m →ₐ[K] K := IsAlgClosed.lift
  refine ⟨φ.comp (Ideal.Quotient.mkₐ K m), hm.eq_of_le (RingHom.ker_ne_top _) ?_⟩
  intro x hx
  simpa using congrArg φ (Ideal.Quotient.eq_zero_iff_mem.mpr hx)

end OAI.NumberTheory.Transcendence.TateAlgebra
