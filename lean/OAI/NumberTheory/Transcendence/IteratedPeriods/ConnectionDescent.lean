module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.ConnectionProperties
import OAI.NumberTheory.Transcendence.Geo.Betti.Lattice
import OAI.NumberTheory.Transcendence.Geo.Smooth.RingCriterion
import all OAI.NumberTheory.Transcendence.Shared.FieldJet

/-!
# Descent of regular singularities and Griffiths transversality

A connection with regular singularities passes to split subobjects and
quotients. Testing a filtration by algebraic projectors against all generic
derivations suffices to prove transversality over every base change.
-/

public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open KaehlerDifferential Matrix

variable {E A : Type} [CommRing E] [CommRing A] [Algebra E A]
  {n m : Type} [Fintype n] [Fintype m]
  {ω : Matrix n n Ω[A⁄E]} {η : Matrix m m Ω[A⁄E]} {f : Matrix m n A}

@[expose] def IsConnectionMorphism (ω : Matrix n n Ω[A⁄E]) (η : Matrix m m Ω[A⁄E])
    (f : Matrix m n A) : Prop :=
  ∀ i j, D E A (f i j) + ∑ k, f k j • η i k = ∑ k, f i k • ω k j

section

variable {K : Type} [CommRing K] [Algebra E K] [Algebra A K] [IsScalarTower E A K]

@[expose] def evaluateDifferential (A : Type) [CommRing A] [Algebra E A] [Algebra A K] [IsScalarTower E A K]
    (δ : Derivation E K K) : Ω[A⁄E] →ₗ[A] K :=
  (δ.liftKaehlerDifferential.restrictScalars A).comp (KaehlerDifferential.map E E A K)

lemma evaluateDifferential_D (δ : Derivation E K K) (a : A) :
    evaluateDifferential A δ (D E A a) = δ (algebraMap A K a) := by
  rw [evaluateDifferential, LinearMap.comp_apply, LinearMap.restrictScalars_apply,
    map_D, Derivation.liftKaehlerDifferential_comp_D]

lemma pullbackConnection_apply (δ : Derivation E K K) (v : n → K) :
    pullbackConnection ω δ v = δ ∘ v + ω.map (evaluateDifferential A δ) *ᵥ v := rfl

lemma IsConnectionMorphism.commutes_pullback (c : IsConnectionMorphism ω η f) (δ : Derivation E K K)
    (v : n → K) :
    pullbackConnection η δ (f.map (algebraMap A K) *ᵥ v) =
      f.map (algebraMap A K) *ᵥ pullbackConnection ω δ v := by
  let g := f.map (algebraMap A K)
  let r := evaluateDifferential A δ
  have h : g.map δ + η.map r * g = g * ω.map r := by
    ext i j
    have := congrArg r (c i j)
    simp only [map_add, map_sum, map_smul, Algebra.smul_def, r, evaluateDifferential_D] at this
    simp_rw [mul_comm _ (evaluateDifferential A δ (η i _))] at this
    exact this
  have leibniz : δ ∘ (g *ᵥ v) = g *ᵥ (δ ∘ v) + g.map δ *ᵥ v := by
    ext i
    simp only [Function.comp_apply, mulVec, dotProduct, map_sum, Derivation.leibniz,
      smul_eq_mul, Pi.add_apply, map_apply, Finset.sum_add_distrib]
    simp_rw [mul_comm _ (δ (g i _))]
  rw [pullbackConnection_apply, pullbackConnection_apply, leibniz, mulVec_add, mulVec_mulVec, add_assoc,
    ← add_mulVec, h, mulVec_mulVec]

end

theorem HasRegularSingularities.of_split_mono [DecidableEq n]
    (h : HasRegularSingularities E A η) (c : IsConnectionMorphism ω η f)
    (split : ∃ g : Matrix n m A, g * f = 1) :
    HasRegularSingularities E A ω := by
  intro _ O K _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
  obtain ⟨p,L,hL,stable⟩ := h O K hd
  let F := f.map (algebraMap A K)
  have hi : Function.Injective F.mulVec := by
    obtain ⟨g,e⟩ := split
    refine Function.LeftInverse.injective (g := (g.map (algebraMap A K)).mulVec) ?_
    intro v
    rw [mulVec_mulVec, ← Matrix.map_mul, e, Matrix.map_one, one_mulVec] <;> simp
  refine ⟨p, _, isLattice_comap L hL F.mulVecLin hi, ?_⟩
  intro δ hδ v hv
  change F *ᵥ pullbackConnection ω (δ.restrictScalars E) v ∈ L
  rw [← c.commutes_pullback]
  exact stable δ hδ hv

theorem HasRegularSingularities.of_split_epi [DecidableEq m]
    (h : HasRegularSingularities E A ω) (c : IsConnectionMorphism ω η f)
    (split : ∃ g : Matrix n m A, f * g = 1) :
    HasRegularSingularities E A η := by
  intro _ O K _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
  obtain ⟨p,L,hL,stable⟩ := h O K hd
  let F := f.map (algebraMap A K)
  have hs : Function.Surjective F.mulVec := by
    intro v
    obtain ⟨g,e⟩ := split
    exact ⟨g.map (algebraMap A K) *ᵥ v, by
      rw [mulVec_mulVec, ← Matrix.map_mul, e, Matrix.map_one, one_mulVec] <;> simp⟩
  refine ⟨p, _, isLattice_map L hL F.mulVecLin hs, ?_⟩
  rintro δ hδ _ ⟨v,hv,rfl⟩
  exact ⟨_, stable δ hδ hv, (c.commutes_pullback (δ.restrictScalars E) v).symm⟩

section
variable {R ι : Type} [CommRing R] [Fintype ι]
  {t : ι → R} {M : ι → Matrix n n R} {p : R →+* A}

omit [Fintype n] in
lemma map_evaluateDifferential_eq_sum {K : Type} [CommRing K] [Algebra E K] [Algebra A K] [IsScalarTower E A K]
    (e : ∀ i j, ω i j = ∑ b, p (M b i j) • D E A (p (t b)))
    (δ : Derivation E K K) :
    ω.map (evaluateDifferential A δ) =
      ∑ b, δ (algebraMap A K (p (t b))) • (M b).map ((algebraMap A K).comp p) := by
  ext i j
  simp only [map_apply, e, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, RingHom.comp_apply,
    map_sum, map_smul, evaluateDifferential_D, Algebra.smul_def]
  simp_rw [mul_comm _ (δ _)]

lemma HasRegularSingularities.of_coefficients (h : RegularSingularConnection.HasRegularSingularities t M)
    (e : ∀ i j, ω i j = ∑ b, p (M b i j) • D E A (p (t b))) :
    HasRegularSingularities E A ω := by
  intro _ O K _ _ _ _ _ _ _ _ _ _ _ _ _ _ hd
  obtain ⟨hp, L,hL,stable⟩ := h O K hd ((algebraMap A K).comp p)
  refine ⟨hp, L,hL, ?_⟩
  intro δ hδ v hv
  dsimp only
  rw [pullbackConnection_apply, map_evaluateDifferential_eq_sum e]
  exact stable δ hδ hv

end

/-! ### Detection on the generic point -/

section

variable {K : Type} [Field K] [Algebra E K] [Algebra A K]
  [IsScalarTower E A K] [CharZero K] [Algebra.FormallySmooth E A]

lemma evaluateDifferential_injective (inj : Function.Injective (algebraMap A K)) {v w : Ω[A⁄E]}
    (h : ∀ δ : Derivation E K K, evaluateDifferential A δ v = evaluateDifferential A δ w) : v = w := by
  have := FieldJet.smooth inj
  have := Algebra.FormallySmooth.comp E A K
  have := (faithfulSMul_iff_algebraMap_injective _ _).mpr inj
  apply Module.Flat.tensorProduct_mk_injective A Ω[A⁄E] K
  apply (Algebra.subsingleton_h1Cotangent_iff_injective_mapBaseChange E A K).mp inferInstance
  simp only [TensorProduct.mk_apply, mapBaseChange_tmul, one_smul]
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff K]
  intro φ
  obtain ⟨δ,rfl⟩ := (linearMapEquivDerivation E K).symm.surjective φ
  rw [map_sub, sub_eq_zero]
  exact h δ

end

section

private lemma connectionOnSections_mulVec (ω : Matrix n n Ω[A⁄E]) (g : Matrix n m A)
    (v : m → A) (i : n) :
    connectionOnSections ω (g *ᵥ v) i =
      (∑ j, v j • connectionOnSections ω (fun k => g k j) i) + ∑ j, g i j • D E A (v j) := by
  simp only [connectionOnSections, mulVec, dotProduct, map_sum, Derivation.leibniz, smul_add,
    Finset.sum_add_distrib, Finset.sum_smul, Finset.smul_sum, smul_smul]
  simp_rw [mul_comm _ (v _)]
  rw [Finset.sum_comm (f := fun k j => (v j * g k j) • ω i k)]
  abel

private lemma connectionOnSections_map {R : Type} [CommRing R] [Algebra E R] [Algebra A R]
    [IsScalarTower E A R] (v : n → A) (i : n) :
    connectionOnSections (ω.map (KaehlerDifferential.map E E A R)) (algebraMap A R ∘ v) i =
      KaehlerDifferential.map E E A R (connectionOnSections ω v i) := by
  simp [connectionOnSections, map_D, algebraMap_smul]

lemma isGriffithsTransverse_of_columns (F : ℤ → Matrix n n A)
    (fixed : ∀ p, F (p-1) * F p = F p)
    (columns : ∀ p i j,
      ∑ k, F (p-1) i k • connectionOnSections ω (fun l => F p l j) k =
        connectionOnSections ω (fun l => F p l j) i) :
    IsGriffithsTransverse E A ω F := by
  intro R _ _ _ _ p v hv
  let a := algebraMap A R
  let M := KaehlerDifferential.map E E A R
  let Y (j) := connectionOnSections ω (fun l => F p l j)
  have formula (i) :
      connectionOnSections (ω.map M) v i =
        (∑ j, v j • M (Y j i)) + ∑ j, a (F p i j) • D E R (v j) := by
    nth_rw 1 [← hv]
    rw [connectionOnSections_mulVec]
    congr 1
    exact Finset.sum_congr rfl fun j _ => congrArg (v j • ·) (connectionOnSections_map _ _)
  dsimp only
  intro i
  dsimp only [M,a] at formula
  simp_rw [formula, smul_add, Finset.sum_add_distrib, Finset.smul_sum]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    have step : ∑ k, F (p-1) i k • Y j k = Y j i := columns ..
    simp_rw [smul_comm _ (v j), algebraMap_smul, ← map_smul]
    rw [← Finset.smul_sum, ← map_sum, step]
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp_rw [smul_smul, ← map_mul]
    rw [← Finset.sum_smul, ← map_sum, ← Matrix.mul_apply, fixed]

private lemma evaluateDifferential_connectionOnSections {K : Type} [Field K] [Algebra E K] [Algebra A K]
    [IsScalarTower E A K] (δ : Derivation E K K) (v : n → A) (i : n) :
    evaluateDifferential A δ (connectionOnSections ω v i) =
      pullbackConnection ω δ (algebraMap A K ∘ v) i := by
  rw [connectionOnSections, pullbackConnection_apply, map_add, map_sum, evaluateDifferential_D]
  simp only [map_smul, Algebra.smul_def, Pi.add_apply, Function.comp_apply,
    mulVec, dotProduct, map_apply]
  simp_rw [mul_comm (algebraMap _ _ _)]

lemma isGriffithsTransverse_of_generic {K : Type} [Field K] [Algebra E K] [Algebra A K]
    [IsScalarTower E A K] [CharZero K] [Algebra.FormallySmooth E A]
    (inj : Function.Injective (algebraMap A K))
    (flag : ℤ → Submodule K (n → K)) (hflag : Antitone flag)
    (h : ∀ p v, v ∈ flag p → ∀ δ : Derivation E K K, pullbackConnection ω δ v ∈ flag (p-1))
    (F : ℤ → Matrix n n A) (hF : ∀ p, IsIdempotentElem (F p))
    (realizes : ∀ p, flag p = ((F p).map (algebraMap A K)).mulVecLin.range) :
    IsGriffithsTransverse E A ω F := by
  classical
  have col (p j) : (fun i => algebraMap A K (F p i j)) ∈ flag p := by
    rw [realizes]
    exact ⟨Pi.single j 1, Matrix.mulVec_single_one ..⟩
  have fixes (p v) (hv : v ∈ flag p) : (F p).map (algebraMap A K) *ᵥ v = v := by
    rw [realizes] at hv
    obtain ⟨w,rfl⟩ := hv
    rw [mulVecLin_apply, mulVec_mulVec, ← Matrix.map_mul, (hF p).eq]
  apply isGriffithsTransverse_of_columns
  · intro p
    ext i j
    apply inj
    simp only [Matrix.mul_apply, map_sum, map_mul]
    exact congrFun (fixes (p-1) _ (hflag (sub_le_self p zero_le_one) (col p j))) i
  · intro p i j
    apply evaluateDifferential_injective inj
    intro δ
    simp only [map_sum, map_smul, evaluateDifferential_connectionOnSections, Algebra.smul_def]
    exact congrFun (fixes (p-1) _ (h p _ (col p j) δ)) i

end

end OAI.NumberTheory.Transcendence.IteratedPeriods
