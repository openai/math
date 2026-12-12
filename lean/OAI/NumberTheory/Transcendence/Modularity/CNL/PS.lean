module

public import Mathlib.RingTheory.KrullDimension.Basic
public import OAI.NumberTheory.Transcendence.Modularity.CNL.Basic
public import Mathlib.RingTheory.MvPowerSeries.Evaluation
public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.RingTheory.MvPowerSeries.NoZeroDivisors
public import Mathlib.RingTheory.MvPowerSeries.Rename
public import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.KrullDimension.Regular

/-!
# Adjoining formal variables

Compact Noetherian local structure, mapping property and density.
We use coefficientwise (`WithPiTopology`) topology.

Take care with Mathlib's diamond when nesting variables: for an algebra
`MvPowerSeries σ R` over another series ring `MvPowerSeries σ O` of the
*same* shape, algebraMap could be coefficientwise base change, or the
constants if `R` is already an algebra over that series ring. Use disjoint
variable types when possible.
-/

@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Filter Function IsLocalRing MvPowerSeries
open scoped MvPowerSeries.WithPiTopology

/-! ### Noetherianity via separating sets of variables -/

section Curry
variable {σ τ R : Type*} [CommRing R]

section
variable {ι : Type*}
variable (e : (σ →₀ ℕ) × (τ →₀ ℕ) ≃+ (ι →₀ ℕ))

omit [CommRing R] in
def curryPSEquiv : MvPowerSeries ι R ≃ MvPowerSeries σ (MvPowerSeries τ R) :=
  (e.symm.toEquiv.arrowCongr (Equiv.refl R)).trans (Equiv.curry _ _ _)

lemma coeff_curryPSEquiv (f : MvPowerSeries ι R) (i j) :
    coeff j (coeff i (curryPSEquiv e f)) = coeff (e (i, j)) f :=
  rfl

/-- Separate variables, given an additive identification of exponent monoids. -/
def curryPS (e : (σ →₀ ℕ) × (τ →₀ ℕ) ≃+ (ι →₀ ℕ)) :
    MvPowerSeries ι R ≃ₐ[R] MvPowerSeries σ (MvPowerSeries τ R) where
  __ := curryPSEquiv e
  map_add' _ _ := rfl
  map_mul' f g := by
    classical
    change curryPSEquiv e _ = curryPSEquiv e _ * curryPSEquiv e _
    ext i j
    simp only [coeff_curryPSEquiv, coeff_mul, map_sum]
    rw [← Finset.sum_product']
    symm
    refine Finset.sum_equiv
      ((Equiv.prodProdProdComm ..).trans (e.toEquiv.prodCongr e.toEquiv))
      (fun ⟨p, q⟩ ↦ ?_) (fun _ _ ↦ rfl)
    simp only [Finset.mem_product, Finset.mem_antidiagonal]
    change _ ↔ e (p.1, q.1) + e (p.2, q.2) = _
    rw [← map_add, e.injective.eq_iff, Prod.ext_iff]
    rfl
  commutes' r := by
    classical
    simp only [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
    change curryPSEquiv e (C r) = C (C r)
    ext i j
    rw [coeff_curryPSEquiv, coeff_C, coeff_C]
    by_cases hi : i = 0 <;> by_cases hj : j = 0 <;>
      simp [coeff_C, hi, hj]

lemma coeff_curryPS (f : MvPowerSeries ι R) (i j) :
    coeff j (coeff i (curryPS e f)) = coeff (e (i, j)) f := rfl

end

variable (σ R)

/-- Peel off one variable. -/
def optionPS :
    MvPowerSeries (Option σ) R ≃ₐ[R] PowerSeries (MvPowerSeries σ R) :=
  curryPS (σ := Unit) <| Finsupp.sumFinsuppAddEquivProdFinsupp.symm.trans
    (Finsupp.domCongr ((Equiv.sumComm Unit σ).trans (Equiv.optionEquivSumPUnit σ).symm))

section
variable (O : Type*) [CommRing O] [Algebra O R]

/-- Constant coefficient as algebra hom. -/
def constantCoeffAlgHom : MvPowerSeries σ R →ₐ[O] R where
  __ := constantCoeff
  commutes' _ := by rw [MvPowerSeries.algebraMap_apply]; exact constantCoeff_C _

@[simp]
lemma constantCoeffAlgHom_apply (f) :
    constantCoeffAlgHom σ R O f = constantCoeff f := rfl

end

/-- Empty variables. -/
def emptyPS [IsEmpty σ] : MvPowerSeries σ R ≃ₐ[R] R where
  __ := constantCoeffAlgHom σ R R
  invFun := C
  right_inv := constantCoeff_C
  left_inv f := by
    change C (constantCoeff f) = f
    ext i
    rw [Subsingleton.elim i 0]
    simp

@[simp]
lemma emptyPS_apply [IsEmpty σ] (f) : emptyPS σ R f = constantCoeff f := rfl

/-- Formal power series over a Noetherian ring in finitely many variables
again form a Noetherian ring. -/
scoped instance psNoetherian [Finite σ] [IsNoetherianRing R] :
    IsNoetherianRing (MvPowerSeries σ R) := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih => exact isNoetherianRing_of_ringEquiv _ (renameEquiv R e).toRingEquiv
  | h_empty => exact isNoetherianRing_of_ringEquiv R (emptyPS _ R).symm.toRingEquiv
  | h_option ih => exact isNoetherianRing_of_ringEquiv _ (optionPS _ R).symm.toRingEquiv

end Curry

scoped instance {σ R : Type*} [TopologicalSpace R] [CompactSpace R] :
    CompactSpace (MvPowerSeries σ R) :=
  inferInstanceAs (CompactSpace ((σ →₀ ℕ) → R))

variable {O : Type} [CommRing O] {R : CNL O}

/-- To recover all instances on the carrier, **open scoped CNL
MvPowerSeries.WithPiTopology**. -/
abbrev ps (R : CNL O) (σ : Type) [Finite σ] : CNL O :=
  of O (MvPowerSeries σ R)

lemma Strict.ps (h : R.Strict) (σ : Type) [Finite σ] : (R.ps σ).Strict :=
  h.of_map (constantCoeffAlgHom ..)

/-! ### Evaluation -/

section Evaluation

variable {A B : Type*} [CommRing A] [Algebra O A] [IsLocalRing A] [IsNoetherianRing A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    [CommRing B] [Algebra O B] [IsLocalRing B] [IsNoetherianRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [CompactSpace B] [T2Space B]
    {σ : Type*} [Finite σ]
    (f : A →ₐ[O] B) (x : σ → B) (hx : ∀ i, x i ∈ maximalIdeal B)

include hx in
lemma exists_evalPS :
    ∃ g : MvPowerSeries σ A →ₐ[O] B, (∀ a, g (C a) = f a) ∧ ∀ i, g (X i) = x i := by
  let := IsTopologicalAddGroup.rightUniformSpace A
  let := IsTopologicalAddGroup.rightUniformSpace B
  have : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  have : IsUniformAddGroup B := isUniformAddGroup_of_addCommGroup
  have := isLinearTopology B
  have he : HasEval x :=
    ⟨fun i ↦ isTopologicallyNilpotent_iff.mpr (hx i), by simp [cofinite_eq_bot]⟩
  let g := eval₂Hom (CNL.continuous f.toRingHom) he
  have hC (a) : g (C a) = f a := by unfold g; rw [coe_eval₂Hom, eval₂_C]; rfl
  have hX (i) : g (X i) = x i := by unfold g; rw [coe_eval₂Hom, eval₂_X]
  refine ⟨⟨g, fun a ↦ ?_⟩, hC, hX⟩
  rw [MvPowerSeries.algebraMap_apply]
  exact (hC _).trans (f.commutes a)

/-- Evaluate power series in a compact Hausdorff Noetherian local algebra.
The variables are required to map into the maximal ideal. -/
def evalPS (hx : ∀ i, x i ∈ maximalIdeal B) : MvPowerSeries σ A →ₐ[O] B :=
  (exists_evalPS f x hx).choose

@[simp]
lemma evalPS_C (a) : evalPS f x hx (C a) = f a := (exists_evalPS f x hx).choose_spec.1 _

@[simp]
lemma evalPS_X (i) : evalPS f x hx (X i) = x i := (exists_evalPS f x hx).choose_spec.2 _

end Evaluation

variable {σ A : Type*} [CommRing A]

lemma algebraMap_ps_apply (a : A) :
    algebraMap A (MvPowerSeries σ A) a = C a := by
  rw [MvPowerSeries.algebraMap_apply, Algebra.algebraMap_self, RingHom.id_apply]

variable (σ O A) in
/-- Include constants. -/
def inclPS [Algebra O A] : A →ₐ[O] MvPowerSeries σ A :=
  IsScalarTower.toAlgHom _ _ _

@[simp]
lemma inclPS_apply [Algebra O A] (a) : inclPS O σ A a = C a :=
  algebraMap_ps_apply _

lemma ps_mem_iff [IsLocalRing A] (f : MvPowerSeries σ A) :
    f ∈ maximalIdeal (MvPowerSeries σ A) ↔ constantCoeff f ∈ maximalIdeal A :=
  not_congr isUnit_iff_constantCoeff

lemma X_mem [IsLocalRing A] (i : σ) :
    X i ∈ maximalIdeal (MvPowerSeries σ A) := by
  rw [ps_mem_iff, constantCoeff_X]; exact Ideal.zero_mem _

section
variable [TopologicalSpace A]

@[elab_as_elim]
lemma psInduction {P : MvPowerSeries σ A → Prop} (f)
    (closed : IsClosed {f | P f}) (const : ∀ a, P (C a))
    (add : ∀ f g, P f → P g → P (f + g))
    (mul_X : ∀ f i, P f → P (f * X i)) : P f := by
  refine WithPiTopology.denseRange_toMvPowerSeries.induction_on f closed ?_
  intro p
  induction p using MvPolynomial.induction_on with
  | C a => rw [MvPolynomial.coe_C]; exact const a
  | add _ _ h k => rw [MvPolynomial.coe_add]; exact add _ _ h k
  | mul_X _ i h => rw [MvPolynomial.coe_mul, MvPolynomial.coe_X]; exact mul_X _ i h

lemma dense_adjoin_ps [Algebra O A] [IsTopologicalRing A] {s : Set A}
    (h : Dense (Algebra.adjoin O s : Set A)) {t : Set (MvPowerSeries σ A)}
    (hC : ∀ a ∈ s, C a ∈ t) (hX : ∀ i, X i ∈ t) :
    Dense (Algebra.adjoin O t : Set (MvPowerSeries σ A)) := by
  let D := (Algebra.adjoin O t).topologicalClosure
  have hc : IsClosed (D : Set (MvPowerSeries σ A)) := isClosed_closure
  have sub : t ⊆ D := Set.Subset.trans Algebra.subset_adjoin subset_closure
  intro f
  change f ∈ D
  refine psInduction f hc ?_ (fun _ _ ↦ add_mem) (fun _ i hf ↦ mul_mem hf (sub (hX i)))
  intro a
  let g := inclPS O σ A
  have cg : Continuous g := by
    simp_rw [show ⇑g = ⇑C from funext (inclPS_apply (O := O))]
    exact WithPiTopology.continuous_C
  rw [← inclPS_apply (O := O)]
  exact mem_of_dense h (D.comap g) (hc.preimage cg)
    (fun a ha ↦ show g a ∈ D from sub (by simpa [g] using hC a ha)) a

variable (σ A) in
lemma dense_adjoin_X [IsTopologicalRing A] :
    Dense (Algebra.adjoin A (Set.range (X : σ → MvPowerSeries σ A)) : Set (MvPowerSeries σ A)) := by
  intro f
  let D := (Algebra.adjoin A (Set.range (X : σ → MvPowerSeries σ A))).topologicalClosure
  change f ∈ D
  refine psInduction f isClosed_closure (fun a ↦ ?_) (fun _ _ ↦ add_mem) ?_
  · rw [← algebraMap_ps_apply]; exact D.algebraMap_mem _
  · intro f i hf
    exact mul_mem hf (subset_closure (Algebra.subset_adjoin (Set.mem_range_self i)))

lemma ps_ext [Algebra O A] [IsLocalRing A] [IsNoetherianRing A] [IsTopologicalRing A]
    [CompactSpace A] [T2Space A] [Finite σ]
    {B : Type*} [CommRing B] [Algebra O B] [IsLocalRing B] [IsNoetherianRing B]
    [TopologicalSpace B] [IsTopologicalRing B] [CompactSpace B] [T2Space B]
    (f g : MvPowerSeries σ A →ₐ[O] B)
    (hC : ∀ a, f (C a) = g (C a)) (hX : ∀ i, f (X i) = g (X i)) :
    f = g := by
  ext p
  refine psInduction p (isClosed_eq (CNL.continuous f) (CNL.continuous g)) hC ?_ ?_
  · intro a b ha hb; rw [map_add, map_add, ha, hb]
  · intro a i ha; rw [map_mul, map_mul, ha, hX]

end

/-! ### Depth of coefficients -/

lemma coeff_mem_pow [IsLocalRing A] {f : MvPowerSeries σ A} {n : ℕ}
    (hf : f ∈ maximalIdeal (MvPowerSeries σ A) ^ n) (d : σ →₀ ℕ) :
    coeff d f ∈ maximalIdeal A ^ (n - Finsupp.degree d) := by
  classical
  induction n generalizing f d with
  | zero => simp
  | succ n ih =>
      rw [pow_succ] at hf
      refine Submodule.mul_induction_on hf ?_ ?_
      · intro f hf g hg
        rw [coeff_mul]
        refine Ideal.sum_mem _ ?_
        rintro ⟨i,j⟩ hij
        have e : Finsupp.degree i + Finsupp.degree j = Finsupp.degree d := by
          rw [← map_add]; exact congrArg _ (Finset.mem_antidiagonal.mp hij)
        have hj : coeff j g ∈ maximalIdeal A ^ (1 - Finsupp.degree j) := by
          by_cases h : Finsupp.degree j = 0
          · rw [(Finsupp.degree_eq_zero_iff _).mp h, map_zero, Nat.sub_zero, pow_one,
              coeff_zero_eq_constantCoeff]
            exact (ps_mem_iff _).mp hg
          · simp [show 1 - Finsupp.degree j = 0 by omega]
        have hm := Ideal.mul_mem_mul (ih hf i) hj
        rw [← pow_add] at hm
        exact Ideal.pow_le_pow_right (by omega) hm
      · intro x y hx hy
        rw [map_add]; exact add_mem hx hy

/-! ### Separation by evaluations -/

section

variable [IsLocalRing O] [IsNoetherianRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    {r : O} (hr : r ∈ maximalIdeal O) (hreg : IsRegular r)

include hr hreg

lemma separatedPS_step [IsLocalRing A] [IsNoetherianRing A] [Algebra O A]
    [TopologicalSpace A] [IsTopologicalRing A] [CompactSpace A] [T2Space A]
    (hA : ∀ x : A, (∀ φ : A →ₐ[O] O, φ x = 0) → x = 0)
    (f : MvPowerSeries Unit A)
    (hf : ∀ φ : MvPowerSeries Unit A →ₐ[O] O, φ f = 0) :
    f = 0 := by
  let eval (φ : A →ₐ[O] O) (n : ℕ) :=
    evalPS φ (fun _ : Unit ↦ r ^ (n+1)) (fun _ ↦
      pow_succ r n ▸ Ideal.mul_mem_left _ _ hr)
  suffices hf' : ∀ m : ℕ, ∀ g, (∀ φ n, eval φ n g = 0) →
      g ∈ maximalIdeal (MvPowerSeries Unit A) ^ m from
    (Ideal.iInf_pow_eq_bot_of_isLocalRing _ Ideal.IsPrime.ne_top').le
      (Ideal.mem_iInf.mpr (fun m ↦ hf' m f fun φ n ↦ hf _))
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
      intro g hg
      obtain ⟨q, hq⟩ : ∃ q, g - C (constantCoeff g) = X () * q :=
        ⟨_, PowerSeries.sub_const_eq_X_mul_shift g⟩
      have he (φ) (n : ℕ) : φ (constantCoeff g) = -(r ^ (n+1) * eval φ n q) := by
        have := congrArg (eval φ n) hq
        rw [map_sub, map_mul, hg, zero_sub, neg_eq_iff_eq_neg] at this
        simpa [eval] using this
      have hc : constantCoeff g = 0 := by
        apply hA
        intro φ
        change φ _ ∈ (⊥ : Ideal O)
        rw [← Ideal.iInf_pow_eq_bot_of_isLocalRing (maximalIdeal O) Ideal.IsPrime.ne_top']
        refine Ideal.mem_iInf.mpr (fun n ↦ ?_)
        rw [he φ n]
        exact neg_mem (Ideal.mul_mem_right _ _
          (Ideal.pow_le_pow_right (Nat.le_succ n) (Ideal.pow_mem_pow hr _)))
      rw [hc, map_zero, sub_zero] at hq
      rw [hq, pow_succ']
      refine Ideal.mul_mem_mul (X_mem _) (ih _ fun φ n ↦ (hreg.pow (n+1)).left ?_)
      have eq := (he φ n).symm
      rw [hc, map_zero, neg_eq_zero] at eq
      simpa using eq

lemma separatedPS [Finite σ] (f : MvPowerSeries σ O)
    (h : ∀ φ : MvPowerSeries σ O →ₐ[O] O, φ f = 0) :
    f = 0 := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
      let g := renameEquiv O e.symm
      exact g.injective ((ih _ fun φ ↦ h (φ.comp g.toAlgHom)).trans (map_zero g).symm)
  | h_empty =>
      exact (emptyPS _ O).injective ((h (emptyPS _ O).toAlgHom).trans (map_zero _).symm)
  | @h_option σ _ ih =>
      let g : MvPowerSeries (Option σ) O ≃ₐ[O] MvPowerSeries Unit (MvPowerSeries σ O) :=
        optionPS σ O
      exact g.injective ((separatedPS_step hr hreg ih _ fun φ ↦
        h (φ.comp g.toAlgHom)).trans (map_zero g).symm)

end

lemma regular_algebraMap {B : Type*} [CommRing B] [Algebra A B]
    [Module.IsTorsionFree A B] {r : A} (hr : IsRegular r) :
    IsRegular (algebraMap A B r) := by
  have h := hr.smul_right_injective B
  simp_rw [Algebra.smul_def] at h
  exact ⟨h, fun x y hxy ↦ h (by simpa [mul_comm] using hxy)⟩

lemma separatedPS_of_torsionFree (R : CNL O) [IsDomain O] [IsDiscreteValuationRing O]
    [Module.IsTorsionFree O R] [Finite σ] (f : MvPowerSeries σ R)
    (h : ∀ φ : MvPowerSeries σ R →ₐ[R] R, φ f = 0) :
    f = 0 := by
  obtain ⟨r, hr⟩ := IsDiscreteValuationRing.exists_irreducible O
  exact separatedPS (CNL.map_mem (algebraMap O R) (show r ∈ maximalIdeal O from hr.not_isUnit))
    (regular_algebraMap (isRegular_iff_ne_zero.mpr hr.ne_zero)) f h

/-! ### Dimension -/

lemma X_mem_jacobson (i : σ) :
    X i ∈ Ring.jacobson (MvPowerSeries σ A) := by
  rw [← Ideal.jacobson_bot, Ideal.mem_jacobson_bot]
  simp [isUnit_iff_constantCoeff]

variable (A) in
lemma powerSeries_dim [IsNoetherianRing A] :
    ringKrullDim (PowerSeries A) = ringKrullDim A + 1 := by
  have ker : Ideal.span ({PowerSeries.X} : Set (PowerSeries A)) =
      RingHom.ker PowerSeries.constantCoeff := by
    ext
    rw [Ideal.mem_span_singleton, PowerSeries.X_dvd_iff, RingHom.mem_ker]
  have reg : IsRegular (PowerSeries.X : PowerSeries A) :=
    isRegular_iff_mem_nonZeroDivisors.mpr MvPowerSeries.X_mem_nonzeroDivisors
  rw [← ringKrullDim_quotient_span_singleton_succ_eq_ringKrullDim_of_mem_jacobson
      (show IsSMulRegular (PowerSeries A) PowerSeries.X from reg.left) (X_mem_jacobson ()),
    ker, ringKrullDim_eq_of_ringEquiv
      (RingHom.quotientKerEquivOfSurjective PowerSeries.constantCoeff_surj)]

variable (σ A) in
lemma mvPowerSeries_dim [IsNoetherianRing A] [Finite σ] :
    ringKrullDim (MvPowerSeries σ A) = ringKrullDim A + Nat.card σ := by
  induction σ using Finite.induction_empty_option with
  | of_equiv e ih =>
      rw [ringKrullDim_eq_of_ringEquiv (renameEquiv A e.symm).toRingEquiv,
        ih, Nat.card_congr e]
  | h_empty => rw [ringKrullDim_eq_of_ringEquiv (emptyPS _ A).toRingEquiv]; simp
  | h_option ih =>
      rw [ringKrullDim_eq_of_ringEquiv (optionPS _ A).toRingEquiv, powerSeries_dim, ih]
      simp [Nat.card_eq_fintype_card, add_assoc]

end OAI.NumberTheory.Transcendence.Modularity.CNL
