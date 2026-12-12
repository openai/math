module

public import OAI.NumberTheory.Transcendence.Modularity.CNL.PS


@[expose] public section
noncomputable section

namespace OAI.NumberTheory.Transcendence.Modularity.CNL

open Function IsLocalRing

/-! ### Growth -/

/-- Volume loss from killing one shallow element.
Used to turn lower bounds on growth into vanishing to high order. -/
class VolumeLoss : Prop where
  bound {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    (R : CNL O) [IsDomain R] (hinj : Injective (algebraMap O R))
    (d : ℕ) (hd : ringKrullDim R ≤ d + 1) :
    ∃ C : ℕ, ∀ (N : ℕ), 0 < N → ∀ (n : ℕ) (I : Ideal R),
      maximalIdeal R ^ N ≤ I → ¬ I ≤ maximalIdeal R ^ n →
      Module.length O (R ⧸ I) ≤ (C * n * N ^ d : ℕ)

/-! ### Products of components -/

/-- A coproduct in the category of compact Noetherian local `O`-algebras. -/
def IsCoproduct {O ι : Type} [CommRing O] {R : ι → CNL O} {T : CNL O}
    (inc : ∀ i, R i →ₐ[O] T) : Prop :=
  ∀ (B : CNL O) (f : ∀ i, R i →ₐ[O] B), ∃! g : T →ₐ[O] B, ∀ i, g.comp (inc i) = f i

class CoproductTheory : Prop where
  coproduct {O ι : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    [Fintype ι] (R : ι → CNL O) (h : ∀ i, (R i).AbsDomain)
    (d : ι → ℕ) (hd : ∀ i, ringKrullDim (R i) ≤ d i + 1) :
    ∃ (T : CNL O) (inc : ∀ i, R i →ₐ[O] T), IsCoproduct inc ∧ T.AbsDomain ∧
      ringKrullDim T ≤ (∑ i, d i : ℕ) + 1
  absDomain_ps {O : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O]
    [TopologicalSpace O] [IsTopologicalRing O] [CompactSpace O] [T2Space O]
    {R : CNL O} (h : R.AbsDomain) (σ : Type) [Finite σ] : (R.ps σ).AbsDomain

section

variable {O : Type} [CommRing O]

open MvPowerSeries in
lemma ps_reflect_mem {A σ : Type*} [CommRing A] [Algebra O A] {x : A} {I : Ideal O}
    (h : C x ∈ I.map (algebraMap O (MvPowerSeries σ A))) :
    x ∈ I.map (algebraMap O A) := by
  have hm := Ideal.mem_map_of_mem constantCoeff h
  rw [constantCoeff_C, Ideal.map_map, show (constantCoeff (σ := σ)).comp (algebraMap O _) =
      algebraMap O A from RingHom.ext fun _ ↦ (constantCoeffAlgHom σ A O).commutes _] at hm
  exact hm

/-- Component maps are injective on the special fiber for coproducts of strict objects. -/
lemma IsCoproduct.reflect_mem [IsLocalRing O] {ι : Type} {R : ι → CNL O} {T : CNL O}
    {inc : ∀ i, R i →ₐ[O] T} (h : IsCoproduct inc) (hs : ∀ i, (R i).Strict)
    {i} {x : R i} (hx : inc i x ∈ (maximalIdeal O).map (algebraMap O T)) :
    x ∈ (maximalIdeal O).map (algebraMap O (R i)) := by
  classical
  let I := (maximalIdeal O).map (algebraMap O (R i))
  have hI : I ≠ ⊤ := ne_top_of_le_ne_top Ideal.IsPrime.ne_top' (map_maximalIdeal_le _)
  let B := (R i).quotient I hI
  let q : R i →ₐ[O] B := Ideal.Quotient.mkₐ O I
  have hq (a) (ha : a ∈ maximalIdeal O) : algebraMap O B a = 0 := by
    rw [← q.commutes]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ ha)
  let u : ResidueField O →ₐ[O] B :=
    Ideal.Quotient.liftₐ _ (Algebra.ofId O B) hq
  let f := Function.update (β := fun j ↦ R j →ₐ[O] B) (fun j ↦ u.comp (hs j).aug) i q
  obtain ⟨g, hg, -⟩ := h B f
  have hg' : g.comp (inc i) = q := (hg i).trans (Function.update_self ..)
  have zero : (maximalIdeal O).map (algebraMap O T) ≤ RingHom.ker g := by
    apply Ideal.map_le_iff_le_comap.mpr
    intro a ha
    rw [Ideal.mem_comap, RingHom.mem_ker, g.commutes]
    exact hq a ha
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change q x = 0
  rw [← hg']
  exact zero hx

end

/-! ### Formal neighborhoods -/

open scoped TensorProduct

/-- Normality, expressed on local rings. -/
def NormalAtPoints (A : Type*) [CommRing A] : Prop :=
  ∀ p : PrimeSpectrum A, IsDomain (Localization.AtPrime p.asIdeal) ∧
    IsIntegrallyClosed (Localization.AtPrime p.asIdeal)

/-- Normality survives power series base change. Used for cusp local rings. -/
class NormalPowerSeries : Prop where
  normal (O : Type) {A : Type} [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] [CharZero O]
    [PerfectField (ResidueField O)] [CommRing A] [Algebra (Polynomial O) A]
    [Module.Finite (Polynomial O) A] [Module.Flat (Polynomial O) A] (h : NormalAtPoints A) :
    NormalAtPoints (PowerSeries O ⊗[Polynomial O] A)


end OAI.NumberTheory.Transcendence.Modularity.CNL
