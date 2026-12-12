module

public import OAI.NumberTheory.Transcendence.IteratedPeriods.SpreadConnectionTheory
import OAI.NumberTheory.Transcendence.Curves.Algebra
public import Mathlib.RingTheory.Derivation.Lie

/-!
# Filtered connection laws under base change

The connection restricts to logarithmic lattices at divisors, lowers the
Hodge filtration by at most one, and preserves Lie brackets of derivations.
These properties are checked on affine pullbacks and allow extension of
the ground ring.
-/

@[expose] public noncomputable section

namespace OAI.NumberTheory.Transcendence.IteratedPeriods

open Matrix KaehlerDifferential TensorProduct Curves

section Laws
variable {n : Type} [Fintype n]

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]

/-- Evaluate the connection on a derivation. -/
def connectionOnDerivation (ω : Matrix n n Ω[R⁄K]) (δ : Derivation K R R) (v : n → R) : n → R :=
  δ.liftKaehlerDifferential ∘ connectionOnSections ω v

/-- Flatness in the derivation bracket formulation, together with additivity and Leibniz. -/
structure IsFlatConnection (ω : Matrix n n Ω[R⁄K]) : Prop where
  add (v w) : connectionOnSections ω (v + w) = connectionOnSections ω v + connectionOnSections ω w
  leibniz (a : R) (v) : connectionOnSections ω (a • v) = (fun i => v i • D K R a) + a • connectionOnSections ω v
  bracket (δ η : Derivation K R R) (v) :
    connectionOnDerivation ω ⁅δ,η⁆ v = connectionOnDerivation ω δ (connectionOnDerivation ω η v) - connectionOnDerivation ω η (connectionOnDerivation ω δ v)

/-- Algebraic transversality for a filtration presented by projectors. -/
def LowersFiltration (ω : Matrix n n Ω[R⁄K]) (F : ℤ → Matrix n n R) : Prop :=
  ∀ p v, F p *ᵥ v = v →
    ∀ i, ∑ j, F (p-1) i j • connectionOnSections ω v j = connectionOnSections ω v i

/-- Logarithmic lattice and lift of a uniformizer derivative at a divisor. -/
def HasLogarithmicLattice (ω : Matrix n n Ω[R⁄K]) (O : Type)
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [Algebra O R] [IsFractionRing O R] : Prop :=
  let π := algebraMap O R
  let m : Set O := IsLocalRing.maximalIdeal O
  (∀ t, Irreducible t → ∃ δ : Derivation K R R,
    δ (π t) = 1 ∧ Set.MapsTo δ (Set.range π) (Set.range π)) ∧
  ∃ L : Submodule O (n → R), L.IsLattice R ∧
    ∀ (δ : Derivation K R R),
      Set.MapsTo δ (Set.range π) (Set.range π) →
      Set.MapsTo δ (π '' m) (π '' m) →
        Set.MapsTo (connectionOnDerivation ω δ) L L

variable {E A : Type} [CommRing E] [CommRing A] [Algebra E A]
variable (K R) [Algebra E K] [Algebra A R] [Algebra E R] [IsScalarTower E K R]
  [IsScalarTower E A R]

/-- Matrix connection on an affine pullback. -/
def mapConnection (ω : Matrix n n Ω[A⁄E]) : Matrix n n Ω[R⁄K] :=
  ω.map (KaehlerDifferential.map E K A R)

variable {K R}

/-- Flatness, transversality, and divisorial regularity after base change. -/
structure FilteredConnectionLaws (ω : Matrix n n Ω[A⁄E]) (F : ℤ → Matrix n n A) : Prop where
  flat (k B : Type) [CommRing k] [CommRing B] [Algebra k B] [Algebra E k]
    [Algebra A B] [Algebra E B] [IsScalarTower E k B] [IsScalarTower E A B] :
    IsFlatConnection (mapConnection k B ω)
  transverse (k B : Type) [CommRing k] [CommRing B] [Algebra k B] [Algebra E k]
    [Algebra A B] [Algebra E B] [IsScalarTower E k B] [IsScalarTower E A B] :
    LowersFiltration (mapConnection k B ω) (fun p => (F p).map (algebraMap A B))
  regular (k B O : Type) [Field k] [Field B] [Algebra k B] [Algebra E k]
    [Algebra A B] [Algebra E B] [IsScalarTower E k B] [IsScalarTower E A B]
    [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [Algebra O B]
    [IsFractionRing O B] [Algebra k O] [IsScalarTower k O B] [Algebra.EssFiniteType k O]
    (_ : k →+* ℂ) :
    HasLogarithmicLattice (mapConnection k B ω) O
  display (i j : n) :
    ∃ l : List (A × A), ω i j = (l.map fun p => p.1 • D E A p.2).sum
end Laws

variable {n : Type} [Fintype n]
variable {E A : Type} [CommRing E] [CommRing A] [Algebra E A]

section

variable {K R : Type} [CommRing K] [CommRing R] [Algebra K R]
  [Algebra E K] [Algebra A R] [Algebra E R] [IsScalarTower E A R] [IsScalarTower E K R]

variable (ω : Matrix n n Ω[A⁄E])

private def exteriorDerivativeTensor (l : List (A × A)) : Ω[A⁄E] ⊗[A] Ω[A⁄E] :=
  (l.map fun p => alternatingTensor (D E A p.1) (D E A p.2)).sum

private def evaluateOnDerivation (δ : Derivation E R R) : Ω[A⁄E] →ₗ[A] R :=
  (δ.liftKaehlerDifferential.restrictScalars A).comp (KaehlerDifferential.map E E A R)

private theorem evaluateOnDerivation_D (δ : Derivation E R R) (a : A) :
    evaluateOnDerivation δ (D E A a) = δ (algebraMap A R a) := by
  simp [evaluateOnDerivation]

private def pairDifferentials (f g : Ω[A⁄E] →ₗ[A] R) :
    Ω[A⁄E] ⊗[A] Ω[A⁄E] →ₗ[A] R :=
  (LinearMap.mul' A R).comp (TensorProduct.map f g)

omit [Algebra E R] [IsScalarTower E A R] in
private theorem pairDifferentials_alternatingTensor (f g : Ω[A⁄E] →ₗ[A] R) (a b : Ω[A⁄E]) :
    pairDifferentials f g (alternatingTensor a b) = f a * g b - g a * f b := by
  simp [pairDifferentials, alternatingTensor, mul_comm]

private theorem derivation_mulVec (δ : Derivation E R R) (y x : n → R) (m : Matrix n n R) :
    δ ∘ (y + m *ᵥ x) =
      δ ∘ y + (m *ᵥ (δ ∘ x) + (m.map δ) *ᵥ x) := by
  funext i
  simp only [Function.comp_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
    map_add, map_sum, Derivation.leibniz, smul_eq_mul, Finset.sum_add_distrib, Matrix.map_apply]
  simp [mul_comm]


variable (δ η : Derivation E R R)

private lemma pairDifferentials_exteriorDerivativeTensor (l : List (A × A)) :
    pairDifferentials (evaluateOnDerivation δ) (evaluateOnDerivation η) (exteriorDerivativeTensor l) =
      δ (evaluateOnDerivation η (omegaExpr E l)) - η (evaluateOnDerivation δ (omegaExpr E l)) -
        evaluateOnDerivation ⁅δ,η⁆ (omegaExpr E l) := by
  unfold exteriorDerivativeTensor omegaExpr
  induction l with
  | nil => simp
  | cons p l ih =>
    simp only [List.map_cons, List.sum_cons, map_add, ih, pairDifferentials_alternatingTensor, map_smul,
      evaluateOnDerivation_D, Algebra.smul_def (R := A), Derivation.leibniz, smul_eq_mul,
      Derivation.commutator_apply]
    ring

private lemma connectionMatrices_commutator (h : ZeroCurvature E A ω) :
    ω.map (evaluateOnDerivation ⁅δ,η⁆) =
      (ω.map (evaluateOnDerivation η)).map δ - (ω.map (evaluateOnDerivation δ)).map η +
      (ω.map (evaluateOnDerivation δ) * ω.map (evaluateOnDerivation η) - ω.map (evaluateOnDerivation η) * ω.map (evaluateOnDerivation δ)) := by
  ext i j
  obtain ⟨l, hl⟩ := h.display i j
  have z : exteriorDerivativeTensor l + ∑ k, alternatingTensor (ω i k) (ω k j) = 0 := h.flat i j l hl
  change omegaExpr E l = ω i j at hl
  replace z := congrArg (pairDifferentials (evaluateOnDerivation δ) (evaluateOnDerivation η)) z
  rw [map_zero, map_add, pairDifferentials_exteriorDerivativeTensor, hl, map_sum] at z
  simp only [pairDifferentials_alternatingTensor, Finset.sum_sub_distrib] at z
  simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.mul_apply, Matrix.map_apply]
  rwa [eq_comm, ← sub_eq_zero, add_sub_right_comm]

theorem ZeroCurvature.pullbackConnection_lie {ω : Matrix n n Ω[A⁄E]} (h : ZeroCurvature E A ω) (v : n → R) :
    pullbackConnection ω ⁅δ,η⁆ v =
      pullbackConnection ω δ (pullbackConnection ω η v) - pullbackConnection ω η (pullbackConnection ω δ v) := by
  have eq (d : Derivation E R R) (v : n → R) :
      pullbackConnection ω d v = d ∘ v + ω.map (evaluateOnDerivation d) *ᵥ v := rfl
  simp only [eq, derivation_mulVec, Matrix.mulVec_add, Matrix.mulVec_mulVec, connectionMatrices_commutator ω δ η h,
    Matrix.add_mulVec, Matrix.sub_mulVec]
  rw [show ⇑(⁅δ,η⁆ : Derivation E R R) ∘ v = δ ∘ (η ∘ v) - η ∘ (δ ∘ v) from rfl]
  abel

variable (K)

private theorem map_connectionOnSections (v : n → R) (i : n) :
    KaehlerDifferential.map E K R R (connectionOnSections (mapConnection E R ω) v i) =
      connectionOnSections (mapConnection K R ω) v i := by
  have hh :
      ((KaehlerDifferential.map E K R R).restrictScalars A).comp
        (KaehlerDifferential.map E E A R) =
      KaehlerDifferential.map E K A R := by
    ext a
    simp
  have hh' (z) :
      KaehlerDifferential.map E K R R (KaehlerDifferential.map E E A R z) =
      KaehlerDifferential.map E K A R z := LinearMap.congr_fun hh z
  simp [connectionOnSections, mapConnection, hh']

variable {K}

theorem connectionOnDerivation_map (δ : Derivation K R R) :
    connectionOnDerivation (mapConnection K R ω) δ = pullbackConnection ω (δ.restrictScalars E) := by
  have hh : δ.liftKaehlerDifferential.comp (KaehlerDifferential.map E K R R) =
      (δ.restrictScalars E).liftKaehlerDifferential := by
    ext; simp
  funext v i
  change δ.liftKaehlerDifferential (connectionOnSections (mapConnection K R ω) v i) = _
  rw [← map_connectionOnSections K ω v i, ← LinearMap.comp_apply, hh]
  simp [connectionOnSections, mapConnection, pullbackConnection, Matrix.mulVec, dotProduct, mul_comm]

variable {ω} (K R)
variable {F : ℤ → Matrix n n A}

theorem ZeroCurvature.isFlat_mapConnection (h : ZeroCurvature E A ω) :
    IsFlatConnection (mapConnection K R ω) := by
  constructor
  · intros; funext
    simp only [connectionOnSections, Pi.add_apply, map_add, add_smul, Finset.sum_add_distrib]
    exact add_add_add_comm ..
  · intros; funext
    simp only [connectionOnSections, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Derivation.leibniz,
      smul_add, Finset.smul_sum, smul_smul]
    abel
  · intro δ η v
    simp only [connectionOnDerivation_map]
    exact h.pullbackConnection_lie (δ.restrictScalars E) (η.restrictScalars E) v

theorem IsGriffithsTransverse.lowersFiltration_mapConnection (h : IsGriffithsTransverse E A ω F) :
    LowersFiltration (mapConnection K R ω) (fun p => (F p).map (algebraMap A R)) := by
  intro p v e i
  have := congrArg (KaehlerDifferential.map E K R R) (h R p v e i)
  rw [map_sum] at this
  simp only [map_smul] at this
  change (∑ j, algebraMap A R (F (p - 1) i j) •
      KaehlerDifferential.map E K R R (connectionOnSections (mapConnection E R ω) v j)) =
    KaehlerDifferential.map E K R R (connectionOnSections (mapConnection E R ω) v i) at this
  simpa only [Matrix.map_apply, map_connectionOnSections] using this

end

theorem ZeroCurvature.filteredConnectionLaws [MarkedSpread.SpreadConnectionTheory]
    {ω : Matrix n n Ω[A⁄E]} {F : ℤ → Matrix n n A}
    (h : ZeroCurvature E A ω) (ht : IsGriffithsTransverse E A ω F) (hr : HasRegularSingularities E A ω) :
    FilteredConnectionLaws ω F where
  flat _ _ := h.isFlat_mapConnection _ _
  transverse _ _ := ht.lowersFiltration_mapConnection _ _
  display i j := by
    obtain ⟨l,hl⟩ := h.display i j
    exact ⟨l,hl.symm⟩
  regular k B O _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ τ := by
    obtain ⟨a,L,lat,ℓ⟩ := MarkedSpread.SpreadConnectionTheory.divisorial h hr k O B τ
    constructor
    · intro t ht
      obtain ⟨δ,h₁,h₂⟩ := a t ht
      exact ⟨δ,h₁,Set.forall_mem_range.mpr h₂⟩
    · refine ⟨L,lat,fun δ h₁ h₂ => ?_⟩
      rw [connectionOnDerivation_map]
      exact ℓ δ (fun a => h₁ (Set.mem_range_self _)) (fun _ ha => h₂ (Set.mem_image_of_mem _ ha))

end OAI.NumberTheory.Transcendence.IteratedPeriods
